import OMAReductions.R_arxiv_1804_09847_R1_H2_R1

-- Reference: google-deepmind/formal-papers-2018 (arxiv/1804.09847, PaperLib.NumberTheory.FunctionField.PolyPrimeSums)
-- Credit: @Oceanswave

namespace OMA.R_arxiv_1804_09847_R1_H2_R1.MertensProof

open OMA.S_arxiv_1804_09847 Polynomial
open scoped Classical

private noncomputable def monicIrred (K : Type) [Field K] [Fintype K] (d : ℕ) : Finset K[X] :=
  (monicOfDegree K d).filter Irreducible

private lemma mem_monicOfDegree {K : Type} [Field K] [Fintype K] (m : ℕ) {f : K[X]} :
    f ∈ monicOfDegree K m ↔ f.Monic ∧ f.natDegree = m := by
  unfold monicOfDegree
  rw [Finset.mem_image]
  constructor
  · rintro ⟨c, -, rfl⟩
    let g : K[X] := ∑ i : Fin m, C (c i) * X ^ (i : ℕ)
    have hg_lt : g.degree < (X ^ m : K[X]).degree := by
      rw [degree_X_pow, Polynomial.degree_lt_iff_coeff_zero]
      intro k hk
      dsimp only [g]
      rw [Polynomial.finsetSum_coeff]
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      rw [Polynomial.coeff_C_mul_X_pow, if_neg]
      have hi : (i : ℕ) < m := i.isLt
      omega
    exact ⟨(monic_X_pow m).add_of_left hg_lt, by
      rw [Polynomial.natDegree_eq_of_degree_eq (Polynomial.degree_add_eq_left_of_degree_lt hg_lt),
        natDegree_X_pow]⟩
  · rintro ⟨hmon, hdeg⟩
    refine ⟨fun i ↦ f.coeff (i : ℕ), Finset.mem_univ _, ?_⟩
    ext k
    rw [Polynomial.coeff_add, Polynomial.coeff_X_pow, Polynomial.finsetSum_coeff]
    simp_rw [Polynomial.coeff_C_mul_X_pow]
    rcases lt_trichotomy k m with hk | rfl | hk
    · rw [if_neg hk.ne, zero_add]
      rw [Finset.sum_eq_single ⟨k, hk⟩]
      · simp
      · intro i _ hi
        have hne : k ≠ (i : ℕ) := fun h ↦ hi (Fin.ext h.symm)
        exact if_neg hne
      · intro hmem
        exact (hmem (Finset.mem_univ _)).elim
    · rw [if_pos rfl]
      have hsum0 : ∑ i : Fin k, (if k = (i : ℕ) then f.coeff (i : ℕ) else 0) = 0 :=
        Finset.sum_eq_zero fun i _ ↦ if_neg (Nat.ne_of_gt i.isLt)
      rw [hsum0, add_zero, ← hdeg, ← Polynomial.leadingCoeff, hmon.leadingCoeff]
    · rw [if_neg hk.ne', zero_add]
      have hsum0 : ∑ i : Fin m, (if k = (i : ℕ) then f.coeff (i : ℕ) else 0) = 0 :=
        Finset.sum_eq_zero fun i _ ↦ if_neg (Nat.ne_of_gt (lt_trans i.isLt hk))
      rw [hsum0, Polynomial.coeff_eq_zero_of_natDegree_lt (hdeg ▸ hk)]

private lemma mem_monicIrred {K : Type} [Field K] [Fintype K] (d : ℕ) {f : K[X]} :
    f ∈ monicIrred K d ↔ f.Monic ∧ Irreducible f ∧ f.natDegree = d := by
  rw [monicIrred, Finset.mem_filter, mem_monicOfDegree]
  tauto

private lemma pairwiseDisjoint_monicIrred (K : Type) [Field K] [Fintype K] :
    Set.PairwiseDisjoint (Set.univ : Set ℕ) (monicIrred K) := by
  intro d₁ _ d₂ _ hne
  rw [Function.onFun, Finset.disjoint_left]
  intro f hf₁ hf₂
  exact hne (((mem_monicIrred d₁).mp hf₁).2.2.symm.trans ((mem_monicIrred d₂).mp hf₂).2.2)

private lemma separable_X_pow_card_pow_sub_X {K : Type} [Field K] [Fintype K]
    {m : ℕ} (hm : 1 ≤ m) :
    (X ^ (Nat.card K ^ m) - X : K[X]).Separable := by
  obtain ⟨p, _, k, _, hcard⟩ := FiniteField.card' K
  have hcast : ((Nat.card K ^ m : ℕ) : K) = 0 := by
    rw [Nat.card_eq_fintype_card, hcard, ← pow_mul, Nat.cast_pow, CharP.cast_eq_zero K p,
      zero_pow (Nat.mul_ne_zero k.pos.ne' (by omega))]
  have hderiv : derivative (X ^ (Nat.card K ^ m) - X : K[X]) = -1 := by
    rw [derivative_sub, derivative_X_pow, derivative_X, hcast, map_zero, zero_mul, zero_sub]
  exact ⟨0, -1, by rw [hderiv]; ring⟩

private lemma sum_divisors_mul_card_monicIrred {K : Type} [Field K] [Fintype K]
    {m : ℕ} (hm : 1 ≤ m) :
    ∑ k ∈ m.divisors, k * (monicIrred K k).card = Fintype.card K ^ m := by
  rw [← Nat.card_eq_fintype_card]
  have hqm : 1 < Nat.card K ^ m := Nat.one_lt_pow (by omega) Finite.one_lt_card
  let f : K[X] := X ^ (Nat.card K ^ m) - X
  have hf_monic : f.Monic := (monic_X_pow (Nat.card K ^ m)).sub_of_left
    (by rw [degree_X, degree_X_pow]; exact_mod_cast hqm)
  have hf_deg : f.natDegree = Nat.card K ^ m := by
    rw [natDegree_sub_eq_left_of_natDegree_lt (by simpa using hqm), natDegree_X_pow]
  have hf_ne : f ≠ 0 := hf_monic.ne_zero
  have hnodup : (UniqueFactorizationMonoid.normalizedFactors f).Nodup :=
    (UniqueFactorizationMonoid.squarefree_iff_nodup_normalizedFactors hf_ne).mp
      (separable_X_pow_card_pow_sub_X (K := K) hm).squarefree
  let S : Finset K[X] := (UniqueFactorizationMonoid.normalizedFactors f).toFinset
  have hmem_monic : ∀ g ∈ S, g.Monic := fun g hg ↦ by
    have hmem := Multiset.mem_toFinset.mp hg
    exact (normalize_eq_self_iff_monic
      (UniqueFactorizationMonoid.ne_zero_of_mem_normalizedFactors hmem)).mp
      (UniqueFactorizationMonoid.normalize_normalized_factor g hmem)
  have hprod_eq : ∏ g ∈ S, g = f := by
    refine eq_of_monic_of_associated (monic_prod_of_monic S _ hmem_monic) hf_monic ?_
    change Associated (S.val.map fun g ↦ g).prod f
    rw [Multiset.map_id', show S.val = UniqueFactorizationMonoid.normalizedFactors f from
      hnodup.dedup]
    exact UniqueFactorizationMonoid.prod_normalizedFactors hf_ne
  have hS_eq : S = m.divisors.biUnion (monicIrred K) := by
    ext g
    simp only [S, Multiset.mem_toFinset, Finset.mem_biUnion, Nat.mem_divisors, mem_monicIrred]
    constructor
    · intro hg
      have hgi := UniqueFactorizationMonoid.irreducible_of_normalized_factor g hg
      have hdvd := UniqueFactorizationMonoid.dvd_of_mem_normalizedFactors hg
      exact ⟨g.natDegree, ⟨hgi.natDegree_dvd_iff_dvd_X_pow_card_pow_sub_X.mpr hdvd, by omega⟩,
        hmem_monic g (Multiset.mem_toFinset.mpr hg), hgi, rfl⟩
    · rintro ⟨k, ⟨hk, _⟩, hgm, hgi, rfl⟩
      rw [UniqueFactorizationMonoid.mem_normalizedFactors_iff' hf_ne]
      exact ⟨hgi, hgm.normalize_eq_self, hgi.natDegree_dvd_iff_dvd_X_pow_card_pow_sub_X.mp hk⟩
  rw [← hf_deg, ← hprod_eq, natDegree_prod_of_monic S _ hmem_monic, hS_eq,
    Finset.sum_biUnion (fun k₁ _ k₂ _ hne ↦
      pairwiseDisjoint_monicIrred K trivial trivial hne)]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Finset.sum_congr rfl fun g hg ↦ ((mem_monicIrred k).mp hg).2.2,
    Finset.sum_const, smul_eq_mul, mul_comm]

private lemma nat_mul_card_monicIrred_le {K : Type} [Field K] [Fintype K]
    {n : ℕ} (hn : 1 ≤ n) : n * (monicIrred K n).card ≤ Fintype.card K ^ n := by
  rw [← sum_divisors_mul_card_monicIrred (K := K) hn]
  exact Finset.single_le_sum (f := fun k ↦ k * (monicIrred K k).card) (fun _ _ ↦ Nat.zero_le _)
    (Nat.mem_divisors.mpr ⟨dvd_rfl, by omega⟩)

private lemma card_monicIrred_le_pow_div {K : Type} [Field K] [Fintype K]
    {n : ℕ} (hn : 1 ≤ n) :
    ((monicIrred K n).card : ℝ) ≤ (Fintype.card K : ℝ) ^ n / (n : ℝ) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  rw [le_div_iff₀ hn_pos, mul_comm]
  exact_mod_cast nat_mul_card_monicIrred_le (K := K) hn

private lemma sum_Icc_inv_eq_harmonic (M : ℕ) :
    (∑ k ∈ Finset.Icc 1 M, (k : ℝ)⁻¹) = (harmonic M : ℝ) := by
  induction M with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_Icc_succ_top (Nat.le_add_left 1 k), ih, harmonic_succ]
    push_cast
    rfl

private lemma mertens_sum_eq_harmonic_add_tail {K : Type} [Field K] [Fintype K] (M : ℕ) :
    ∑ d ∈ Finset.Icc 1 M, ((monicIrred K d).card : ℝ) *
        -Real.log (1 - ((Fintype.card K : ℝ) ^ d)⁻¹) =
      (harmonic M : ℝ) + ∑ d ∈ Finset.Icc 1 M, ((monicIrred K d).card : ℝ) *
        ∑' j : ℕ, (((Fintype.card K : ℝ) ^ d)⁻¹) ^ (j + M / d + 1) /
          ((j + M / d + 1 : ℕ) : ℝ) := by
  set q : ℝ := (Fintype.card K : ℝ)
  have hq2 : (2 : ℝ) ≤ q := by
    change (2 : ℝ) ≤ (Fintype.card K : ℝ)
    exact_mod_cast (show 2 ≤ Fintype.card K from Fintype.one_lt_card)
  have hq0 : q ≠ 0 := by linarith
  have hlog (d : ℕ) (hd : 1 ≤ d) :
      -Real.log (1 - (q ^ d)⁻¹) =
        (∑ k ∈ Finset.range (M / d), ((q ^ d)⁻¹) ^ (k + 1) / ((k + 1 : ℕ) : ℝ)) +
          ∑' j : ℕ, ((q ^ d)⁻¹) ^ (j + M / d + 1) / ((j + M / d + 1 : ℕ) : ℝ) := by
    have hqd : (2 : ℝ) ≤ q ^ d := (hq2.trans_eq (pow_one q).symm).trans
      (pow_le_pow_right₀ (by linarith) hd)
    have hx_lt : |(q ^ d)⁻¹| < 1 := by
      rw [abs_of_pos (by positivity)]; exact inv_lt_one_of_one_lt₀ (by linarith)
    have hs := Real.hasSum_pow_div_log_of_abs_lt_one hx_lt
    rw [← hs.tsum_eq, (hs.summable.sum_add_tsum_nat_add (M / d)).symm]
    congr 1
    · exact Finset.sum_congr rfl fun k _ ↦ by push_cast; rfl
    · exact tsum_congr fun j ↦ by
        rw [show j + M / d + 1 = j + (M / d) + 1 by omega]; push_cast; rfl
  have hsplit_sum :
      ∑ d ∈ Finset.Icc 1 M, ((monicIrred K d).card : ℝ) * (-Real.log (1 - (q ^ d)⁻¹)) =
        (∑ d ∈ Finset.Icc 1 M, ∑ k ∈ Finset.range (M / d),
          ((monicIrred K d).card : ℝ) * (((q ^ d)⁻¹) ^ (k + 1) / ((k + 1 : ℕ) : ℝ))) +
          ∑ d ∈ Finset.Icc 1 M, ((monicIrred K d).card : ℝ) *
            ∑' j : ℕ, ((q ^ d)⁻¹) ^ (j + M / d + 1) / ((j + M / d + 1 : ℕ) : ℝ) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun d hd ↦ by
      rw [hlog d (Finset.mem_Icc.mp hd).1, mul_add, Finset.mul_sum]
  rw [hsplit_sum]
  congr 1
  have hbij :
      ∑ p ∈ (Finset.Icc 1 M).sigma (fun d ↦ Finset.range (M / d)),
          ((monicIrred K p.1).card : ℝ) * (((q ^ p.1)⁻¹) ^ (p.2 + 1) / ((p.2 + 1 : ℕ) : ℝ)) =
        ∑ r ∈ (Finset.Icc 1 M).sigma Nat.divisors,
          ((r.2 * (monicIrred K r.2).card : ℕ) : ℝ) * (q ^ r.1)⁻¹ / (r.1 : ℝ) := by
    refine Finset.sum_bij (fun p _ ↦ ⟨p.1 * (p.2 + 1), p.1⟩) ?_ ?_ ?_ ?_
    · rintro ⟨d, k⟩ hp
      simp only [Finset.mem_sigma, Finset.mem_Icc, Finset.mem_range] at hp ⊢
      have hmul_le : d * (k + 1) ≤ M :=
        mul_comm (k + 1) d ▸ (Nat.le_div_iff_mul_le hp.1.1).mp hp.2
      exact ⟨⟨by nlinarith [hp.1.1], hmul_le⟩,
        Nat.mem_divisors.mpr ⟨⟨k + 1, rfl⟩, by nlinarith [hp.1.1]⟩⟩
    · rintro ⟨d₁, k₁⟩ hp₁ ⟨d₂, k₂⟩ hp₂ heq
      simp only [Finset.mem_sigma, Finset.mem_Icc] at hp₁ hp₂
      obtain ⟨hmul, rfl⟩ := Sigma.mk.injEq _ _ _ _ ▸ heq
      have hk : k₁ + 1 = k₂ + 1 := mul_left_cancel₀ (by omega : d₁ ≠ 0) hmul
      obtain rfl : k₁ = k₂ := by omega
      rfl
    · rintro ⟨m, d⟩ hr
      simp only [Finset.mem_sigma, Finset.mem_Icc, Nat.mem_divisors] at hr
      obtain ⟨⟨hm1, hmM⟩, ⟨⟨k, hmk⟩, _⟩⟩ := hr
      have hd1 : 1 ≤ d := Nat.pos_of_dvd_of_pos ⟨k, hmk⟩ (by omega)
      have hk1 : 1 ≤ k := Nat.pos_of_ne_zero (fun h0 ↦ by simp [h0] at hmk; omega)
      refine ⟨⟨d, k - 1⟩, Finset.mem_sigma.mpr ⟨Finset.mem_Icc.mpr ⟨hd1, ?_⟩,
        Finset.mem_range.mpr ?_⟩, ?_⟩
      · dsimp only; have : d ≤ d * k := Nat.le_mul_of_pos_right d hk1; omega
      · dsimp only
        have hle : k ≤ M / d := (Nat.le_div_iff_mul_le hd1).mpr (by rw [mul_comm, ← hmk]; exact hmM)
        omega
      · ext <;> simp [Nat.sub_add_cancel hk1, hmk]
    · rintro ⟨d, k⟩ hp
      simp only [Finset.mem_sigma, Finset.mem_Icc] at hp
      have hd0 : (d : ℝ) ≠ 0 := by exact_mod_cast (by omega : d ≠ 0)
      have hk0 : ((k + 1 : ℕ) : ℝ) ≠ 0 := by positivity
      rw [← inv_pow, ← pow_mul]
      push_cast
      field_simp [hd0, hk0]
      rw [mul_assoc, ← mul_pow, one_div_mul_cancel hq0, one_pow, mul_one]
  have hsig1 :
      ∑ d ∈ Finset.Icc 1 M, ∑ k ∈ Finset.range (M / d),
          ((monicIrred K d).card : ℝ) * (((q ^ d)⁻¹) ^ (k + 1) / ((k + 1 : ℕ) : ℝ)) =
        ∑ p ∈ (Finset.Icc 1 M).sigma (fun d ↦ Finset.range (M / d)),
          ((monicIrred K p.1).card : ℝ) * (((q ^ p.1)⁻¹) ^ (p.2 + 1) / ((p.2 + 1 : ℕ) : ℝ)) :=
    (Finset.sum_sigma (Finset.Icc 1 M) (fun d ↦ Finset.range (M / d))
      fun p ↦ ((monicIrred K p.1).card : ℝ) *
        (((q ^ p.1)⁻¹) ^ (p.2 + 1) / ((p.2 + 1 : ℕ) : ℝ))).symm
  rw [hsig1, hbij, Finset.sum_sigma]
  have hinner : ∑ m ∈ Finset.Icc 1 M, ∑ d ∈ m.divisors,
      ((d * (monicIrred K d).card : ℕ) : ℝ) * (q ^ m)⁻¹ / (m : ℝ) =
      ∑ m ∈ Finset.Icc 1 M, (m : ℝ)⁻¹ := by
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    have hsum_witt : ∑ d ∈ m.divisors, ((d * (monicIrred K d).card : ℕ) : ℝ) = q ^ m := by
      simpa [q] using congrArg (Nat.cast : ℕ → ℝ)
        (sum_divisors_mul_card_monicIrred (K := K) (Finset.mem_Icc.mp hm).1)
    simp_rw [div_eq_mul_inv, mul_assoc, ← Finset.sum_mul, hsum_witt]
    field_simp [pow_ne_zero m hq0]
  rw [hinner, sum_Icc_inv_eq_harmonic]

private lemma harmonic_le_mertens_sum {K : Type} [Field K] [Fintype K] (M : ℕ) :
    (harmonic M : ℝ) ≤
      ∑ d ∈ Finset.Icc 1 M, ((monicIrred K d).card : ℝ) *
        -Real.log (1 - ((Fintype.card K : ℝ) ^ d)⁻¹) := by
  rw [mertens_sum_eq_harmonic_add_tail]
  have htail_nn : 0 ≤ ∑ d ∈ Finset.Icc 1 M, ((monicIrred K d).card : ℝ) *
      ∑' j : ℕ, (((Fintype.card K : ℝ) ^ d)⁻¹) ^ (j + M / d + 1) /
        ((j + M / d + 1 : ℕ) : ℝ) :=
    Finset.sum_nonneg fun _ _ ↦ mul_nonneg (Nat.cast_nonneg _) (tsum_nonneg fun _ ↦ by positivity)
  linarith

private lemma div_mul_add_one_ge_half_add_one {M d : ℕ} (hd1 : 1 ≤ d) (hdM : d ≤ M) :
    M / 2 + 1 ≤ (M / d) * d := by
  have hmod : d * (M / d) + M % d = M := Nat.div_add_mod M d
  have hmul : (M / d) * d = d * (M / d) := Nat.mul_comm _ _
  have hlt : M % d < d := Nat.mod_lt M hd1
  rcases le_or_gt d (M / 2) with hle | hgt
  · omega
  · have hdiv1 : M / d = 1 := by
      have h1 : 1 ≤ M / d := Nat.div_pos hdM hd1
      have h2 : M / d < 2 := (Nat.div_lt_iff_lt_mul hd1).mpr (by omega)
      omega
    rw [hdiv1, one_mul]
    omega

private lemma mertens_sum_sub_harmonic_le {K : Type} [Field K] [Fintype K]
    {M : ℕ} (hM : 1 ≤ M) :
    (∑ d ∈ Finset.Icc 1 M, ((monicIrred K d).card : ℝ) *
        -Real.log (1 - ((Fintype.card K : ℝ) ^ d)⁻¹)) - (harmonic M : ℝ) ≤
      ((2 : ℝ) ^ (M / 2))⁻¹ := by
  set q : ℝ := (Fintype.card K : ℝ)
  have hq2 : (2 : ℝ) ≤ q := by
    change (2 : ℝ) ≤ (Fintype.card K : ℝ)
    exact_mod_cast (show 2 ≤ Fintype.card K from Fintype.one_lt_card)
  rw [mertens_sum_eq_harmonic_add_tail, add_sub_cancel_left]
  have hterm (d : ℕ) (hd : d ∈ Finset.Icc 1 M) :
      ((monicIrred K d).card : ℝ) *
          ∑' j : ℕ, ((q ^ d)⁻¹) ^ (j + M / d + 1) / ((j + M / d + 1 : ℕ) : ℝ) ≤
        2 * ((2 : ℝ) ^ (M / 2 + 1))⁻¹ / ((M : ℝ) + 1) := by
    obtain ⟨hd1, hdM⟩ := Finset.mem_Icc.mp hd
    set r : ℝ := (q ^ d)⁻¹
    have hr0 : 0 ≤ r := by positivity
    have hqd2 : (2 : ℝ) ≤ q ^ d := (hq2.trans_eq (pow_one q).symm).trans
      (pow_le_pow_right₀ (by linarith) hd1)
    have hr_half : r ≤ 1 / 2 := by simpa [r, one_div] using inv_anti₀ (by norm_num) hqd2
    have hr1 : r < 1 := by linarith
    have hgeom : ∑' j : ℕ, r ^ j = (1 - r)⁻¹ := by
      simpa using (hasSum_geometric_of_lt_one hr0 hr1).tsum_eq
    have hs_geom : Summable (fun j : ℕ ↦ r ^ (M / d + 1) / ((M / d + 1 : ℕ) : ℝ) * r ^ j) :=
      (summable_geometric_of_lt_one hr0 hr1).mul_left _
    have hle_j : ∀ j : ℕ, r ^ (j + M / d + 1) / ((j + M / d + 1 : ℕ) : ℝ) ≤
        r ^ (M / d + 1) / ((M / d + 1 : ℕ) : ℝ) * r ^ j := fun j ↦ by
      have hpow : r ^ (j + M / d + 1) = r ^ (M / d + 1) * r ^ j := by
        rw [← pow_add]; congr 1; omega
      rw [hpow, div_mul_eq_mul_div]
      exact div_le_div_of_nonneg_left (by positivity) (by positivity)
        (by exact_mod_cast (by omega : M / d + 1 ≤ j + M / d + 1))
    have htsum_le : ∑' j : ℕ, r ^ (j + M / d + 1) / ((j + M / d + 1 : ℕ) : ℝ) ≤
        2 * (r ^ (M / d + 1) / ((M / d + 1 : ℕ) : ℝ)) := by
      have hs_lhs : Summable (fun j : ℕ ↦ r ^ (j + M / d + 1) / ((j + M / d + 1 : ℕ) : ℝ)) :=
        Summable.of_nonneg_of_le (fun _ ↦ by positivity) hle_j hs_geom
      have h1 := hs_lhs.tsum_le_tsum hle_j hs_geom
      rw [tsum_mul_left, hgeom] at h1
      have hinv1r : (1 - r)⁻¹ ≤ 2 := by rw [inv_le_iff_one_le_mul₀ (by linarith)]; linarith
      have hnn : 0 ≤ r ^ (M / d + 1) / ((M / d + 1 : ℕ) : ℝ) := by positivity
      exact h1.trans (by nlinarith)
    have hpi := card_monicIrred_le_pow_div (K := K) hd1
    have hmul_le : ((monicIrred K d).card : ℝ) *
          (2 * (r ^ (M / d + 1) / ((M / d + 1 : ℕ) : ℝ))) ≤
        2 * ((q ^ d)⁻¹) ^ (M / d) / (((M / d + 1 : ℕ) : ℝ) * (d : ℝ)) := by
      have hqd_pos : 0 < q ^ d := by positivity
      have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd1
      have hM1_pos : (0 : ℝ) < ((M / d + 1 : ℕ) : ℝ) := by positivity
      calc ((monicIrred K d).card : ℝ) * (2 * (r ^ (M / d + 1) / ((M / d + 1 : ℕ) : ℝ)))
          ≤ (q ^ d / (d : ℝ)) * (2 * (r ^ (M / d + 1) / ((M / d + 1 : ℕ) : ℝ))) :=
            mul_le_mul_of_nonneg_right hpi (by positivity)
        _ = 2 * ((q ^ d)⁻¹) ^ (M / d) / (((M / d + 1 : ℕ) : ℝ) * (d : ℝ)) := by
            dsimp [r]; rw [pow_succ]; field_simp [hqd_pos.ne', hd_pos.ne', hM1_pos.ne']
    have hden_ge : (M : ℝ) + 1 ≤ ((M / d + 1 : ℕ) : ℝ) * (d : ℝ) := by
      have hnat : M + 1 ≤ (M / d + 1) * d := by
        rw [add_mul, one_mul]
        have hdm := Nat.div_add_mod M d
        have hmc : d * (M / d) = (M / d) * d := Nat.mul_comm _ _
        have hlt := Nat.mod_lt M hd1
        omega
      exact_mod_cast hnat
    have hpow_le : ((q ^ d)⁻¹) ^ (M / d) ≤ ((2 : ℝ) ^ (M / 2 + 1))⁻¹ := by
      rw [inv_pow, ← pow_mul, mul_comm d (M / d)]
      exact inv_anti₀ (by positivity)
        ((pow_le_pow_right₀ (by norm_num) (div_mul_add_one_ge_half_add_one hd1 hdM)).trans
          (pow_le_pow_left₀ (by norm_num) hq2 ((M / d) * d)))
    calc ((monicIrred K d).card : ℝ) *
            ∑' j : ℕ, ((q ^ d)⁻¹) ^ (j + M / d + 1) / ((j + M / d + 1 : ℕ) : ℝ)
        ≤ ((monicIrred K d).card : ℝ) * (2 * (r ^ (M / d + 1) / ((M / d + 1 : ℕ) : ℝ))) :=
          mul_le_mul_of_nonneg_left htsum_le (Nat.cast_nonneg _)
      _ ≤ 2 * ((q ^ d)⁻¹) ^ (M / d) / (((M / d + 1 : ℕ) : ℝ) * (d : ℝ)) := hmul_le
      _ ≤ 2 * ((2 : ℝ) ^ (M / 2 + 1))⁻¹ / ((M : ℝ) + 1) :=
          div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hpow_le (by norm_num))
            (by positivity) hden_ge
  calc ∑ d ∈ Finset.Icc 1 M, ((monicIrred K d).card : ℝ) *
          ∑' j : ℕ, ((q ^ d)⁻¹) ^ (j + M / d + 1) / ((j + M / d + 1 : ℕ) : ℝ)
      ≤ ∑ _d ∈ Finset.Icc 1 M, (2 * ((2 : ℝ) ^ (M / 2 + 1))⁻¹ / ((M : ℝ) + 1)) :=
        Finset.sum_le_sum hterm
    _ = ((M : ℝ) / ((M : ℝ) + 1)) * ((2 : ℝ) ^ (M / 2))⁻¹ := by
        simp only [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul, Nat.add_sub_cancel]
        rw [pow_succ]; field_simp
    _ ≤ 1 * ((2 : ℝ) ^ (M / 2))⁻¹ :=
        mul_le_mul_of_nonneg_right ((div_le_one (by positivity)).mpr (by linarith)) (by positivity)
    _ = ((2 : ℝ) ^ (M / 2))⁻¹ := one_mul _

private lemma nat_le_two_mul_two_pow_half (M : ℕ) : M ≤ 2 * 2 ^ (M / 2) := by
  induction M using Nat.strong_induction_on with
  | h M ih =>
    rcases lt_or_ge M 4 with hlt | hge
    · interval_cases M <;> decide
    · have ih2 := ih (M - 2) (by omega)
      have hdiv : M / 2 = (M - 2) / 2 + 1 := by omega
      rw [hdiv, pow_succ]
      omega

private lemma harmonic_sub_log_sub_eulerMascheroni_bounds {M : ℕ} (hM : 0 < M) :
    0 ≤ (harmonic M : ℝ) - Real.log (M : ℝ) - Real.eulerMascheroniConstant ∧
      (harmonic M : ℝ) - Real.log (M : ℝ) - Real.eulerMascheroniConstant ≤ 1 / (M : ℝ) := by
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  have hM1_pos : (0 : ℝ) < (M : ℝ) + 1 := by positivity
  have hhi := Real.eulerMascheroniConstant_lt_eulerMascheroniSeq' M
  simp only [Real.eulerMascheroniSeq', hM.ne', ↓reduceIte] at hhi
  have hlo := Real.eulerMascheroniSeq_lt_eulerMascheroniConstant M
  dsimp only [Real.eulerMascheroniSeq] at hlo
  have hlog : Real.log ((M : ℝ) + 1) - Real.log (M : ℝ) ≤ 1 / (M : ℝ) := by
    rw [← Real.log_div hM1_pos.ne' hM_pos.ne']
    refine (Real.log_le_sub_one_of_pos (div_pos hM1_pos hM_pos)).trans_eq ?_
    field_simp [hM_pos.ne']
    ring
  exact ⟨by linarith, by linarith⟩

end OMA.R_arxiv_1804_09847_R1_H2_R1.MertensProof

theorem OMA.solution : OMA.R_arxiv_1804_09847_R1_H2_R1.H2 := by
  intro K _ _
  refine ⟨3, fun M hM ↦ ?_⟩
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  have hge := OMA.R_arxiv_1804_09847_R1_H2_R1.MertensProof.harmonic_le_mertens_sum (K := K) M
  have hle := OMA.R_arxiv_1804_09847_R1_H2_R1.MertensProof.mertens_sum_sub_harmonic_le
    (K := K) hM
  have hpow : ((2 : ℝ) ^ (M / 2))⁻¹ ≤ 2 / (M : ℝ) := by
    rw [inv_eq_one_div, div_le_div_iff₀ (by positivity) hM_pos, one_mul]
    exact_mod_cast OMA.R_arxiv_1804_09847_R1_H2_R1.MertensProof.nat_le_two_mul_two_pow_half M
  have ⟨hh0, hh1⟩ :=
    OMA.R_arxiv_1804_09847_R1_H2_R1.MertensProof.harmonic_sub_log_sub_eulerMascheroni_bounds hM
  change |∑ d ∈ Finset.Icc 1 M,
      ((OMA.R_arxiv_1804_09847_R1_H2_R1.MertensProof.monicIrred K d).card : ℝ) *
        -Real.log (1 - ((Fintype.card K : ℝ) ^ d)⁻¹) - Real.log (M : ℝ) -
      Real.eulerMascheroniConstant| ≤ 3 / (M : ℝ)
  rw [abs_of_nonneg (by linarith)]
  have h3 : 2 / (M : ℝ) + 1 / (M : ℝ) = 3 / (M : ℝ) := by ring
  linarith
