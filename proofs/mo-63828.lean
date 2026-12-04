import OMAStatements.S_mo_63828

namespace OMA_mo_63828_aux

open MvPolynomial

lemma eval_d_eq_charpoly_eval {F K : Type*} [Field F] [CommRing K]
    (i : F →+* K) {n : ℕ} (M : Matrix (Fin n) (Fin n) F) (z : K) :
    MvPolynomial.eval₂Hom i (fun ij : Fin n × Fin n => if ij.1 = ij.2 then z else 0)
      (OMA.S_mo_63828.d M) =
    (M.charpoly.map i).eval z := by
  unfold OMA.S_mo_63828.d Matrix.charpoly
  rw [RingHom.map_det]
  rw [← Polynomial.eval₂_eq_eval_map]
  change Matrix.det _ = Polynomial.eval₂RingHom i z (Matrix.det (Matrix.charmatrix M))
  rw [RingHom.map_det]
  congr 1
  ext r s
  by_cases h : r = s
  · subst h
    simp [Matrix.charmatrix, Matrix.diagonal_apply_eq]
  · simp [Matrix.charmatrix, Matrix.diagonal_apply_ne, h]

lemma exists_good_m {F : Type*} [Field F] [Fintype F] (t : ℕ)
    (hN : 12 * t ^ 2 + 6 < Fintype.card F) :
    ∃ m : ℕ, 6 * t ^ 2 < m ∧ (m : F) ≠ 0 ∧ m ∣ (Fintype.card F - 2) := by
  set q := Fintype.card F
  set p := ringChar F
  have : CharP F p := ringChar.charP F
  obtain ⟨r, hp_prime, hr⟩ := FiniteField.card F p
  have hq_pr : q = p ^ (r : ℕ) := hr
  have hp_dvd_q : p ∣ q := by
    rw [hq_pr]
    exact dvd_pow_self p (PNat.ne_zero r)
  by_cases hp2 : p = 2
  · refine ⟨(q - 2) / 2, ?_, ?_, ?_⟩
    · omega
    · rw [Ne, CharP.cast_eq_zero_iff F p, hp2]
      have hr3 : 3 ≤ (r : ℕ) := by
        by_contra hlt
        have hr_le : (r : ℕ) ≤ 2 := by omega
        have hq_le : q ≤ 4 := by
          rw [hq_pr, hp2]
          calc 2 ^ (r : ℕ) ≤ 2 ^ 2 := Nat.pow_le_pow_right (by omega) hr_le
            _ = 4 := by norm_num
        omega
      have hq_eq : q = 2 ^ (r : ℕ) := by rw [hq_pr, hp2]
      have hsub : (q - 2) / 2 = 2 ^ ((r : ℕ) - 1) - 1 := by
        have h1 : 2 ^ (r : ℕ) = 2 * 2 ^ ((r : ℕ) - 1) := by
          conv_lhs => rw [show (r : ℕ) = ((r : ℕ) - 1) + 1 by omega, pow_succ']
        omega
      rw [hsub]
      have h2ge2 : 2 ≤ 2 ^ ((r : ℕ) - 1) := by
        have : 2 ^ 1 ≤ 2 ^ ((r : ℕ) - 1) := Nat.pow_le_pow_right (by omega) (by omega)
        simpa using this
      obtain ⟨u, hu⟩ : 2 ∣ 2 ^ ((r : ℕ) - 1) := dvd_pow_self 2 (by omega)
      rintro ⟨v, hv⟩
      omega
    · obtain ⟨u, hu⟩ : 2 ∣ q := hp2 ▸ hp_dvd_q
      refine ⟨2, ?_⟩
      omega
  · refine ⟨q - 2, ?_, ?_, dvd_refl _⟩
    · omega
    · rw [Ne, CharP.cast_eq_zero_iff F p]
      intro hdvd
      have hp_dvd_2 : p ∣ 2 := by
        have hsub : q - (q - 2) = 2 := by omega
        rw [← hsub]
        exact Nat.dvd_sub hp_dvd_q hdvd
      have hp_le_2 : p ≤ 2 := Nat.le_of_dvd (by omega) hp_dvd_2
      have hp_ge_2 : 2 ≤ p := hp_prime.two_le
      omega

end OMA_mo_63828_aux

theorem OMA.solution : type_of% @OMA.S_mo_63828.main := by
  classical
  intro t
  refine ⟨12 * t ^ 2 + 6, ?_⟩
  intro F _ _ hN A B _hInj
  set q := Fintype.card F
  obtain ⟨m, hm_gt, hm_ne, hm_dvd⟩ := OMA_mo_63828_aux.exists_good_m t hN
  have hm_pos : 0 < m := by omega
  let fpoly : Polynomial F := Polynomial.X ^ m - 1
  let K := fpoly.SplittingField
  let iFK : F →+* K := algebraMap F K
  have hf_sep : fpoly.Separable := by
    have h1 : fpoly = Polynomial.X ^ m - Polynomial.C (1 : F) := by simp [fpoly]
    rw [h1]
    exact Polynomial.separable_X_pow_sub_C (1 : F) hm_ne one_ne_zero
  let gpoly : Polynomial K := fpoly.map iFK
  have hg_sep : gpoly.Separable := hf_sep.map
  have hg_splits : gpoly.Splits := Polynomial.SplittingField.splits fpoly
  have hg_deg : gpoly.natDegree = m := by
    have hf_deg : fpoly.natDegree = m := by
      have h1 : fpoly = Polynomial.X ^ m - Polynomial.C (1 : F) := by simp [fpoly]
      rw [h1]
      exact Polynomial.natDegree_X_pow_sub_C
    rw [Polynomial.natDegree_map_eq_of_injective iFK.injective, hf_deg]
  have hg_roots_card : gpoly.roots.toFinset.card = m := by
    rw [Multiset.toFinset_card_of_nodup (Polynomial.nodup_roots hg_sep)]
    rw [Polynomial.splits_iff_card_roots.mp hg_splits, hg_deg]
  let pA : Fin t → Polynomial K := fun k => ((A k).charpoly).map iFK
  let pB : Fin t → Polynomial K := fun k =>
    (((B k).charpoly).comp (Polynomial.X ^ 2) - (B k).charpoly).map iFK
  have hpA_card : ∀ k : Fin t, (pA k).roots.toFinset.card ≤ 2 * t := by
    intro k
    have hdeg : (pA k).natDegree = 2 * t := by
      rw [Polynomial.natDegree_map_eq_of_injective iFK.injective,
        Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]
    calc (pA k).roots.toFinset.card
        ≤ (pA k).roots.card := Multiset.toFinset_card_le _
      _ ≤ (pA k).natDegree := Polynomial.card_roots' _
      _ = 2 * t := hdeg
  have hpB_deg : ∀ k : Fin t, (pB k).natDegree = 4 * t := by
    intro k
    have ht_pos : 0 < t := Nat.pos_of_ne_zero (by intro ht0; subst ht0; exact Fin.elim0 k)
    have hdeg1 : ((B k).charpoly).natDegree = 2 * t := by
      rw [Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]
    have hdeg2 : (((B k).charpoly).comp (Polynomial.X ^ 2)).natDegree = 4 * t := by
      rw [Polynomial.natDegree_comp, hdeg1, Polynomial.natDegree_X_pow]
      ring
    have hdeg_sub :
        (((B k).charpoly).comp (Polynomial.X ^ 2) - (B k).charpoly).natDegree = 4 * t := by
      rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt (by omega)]
      exact hdeg2
    rw [Polynomial.natDegree_map_eq_of_injective iFK.injective, hdeg_sub]
  have hpB_card : ∀ k : Fin t, (pB k).roots.toFinset.card ≤ 4 * t := by
    intro k
    calc (pB k).roots.toFinset.card
        ≤ (pB k).roots.card := Multiset.toFinset_card_le _
      _ ≤ (pB k).natDegree := Polynomial.card_roots' _
      _ = 4 * t := hpB_deg k
  let bad : Finset K :=
    (Finset.univ.biUnion fun k : Fin t => (pA k).roots.toFinset) ∪
    (Finset.univ.biUnion fun k : Fin t => (pB k).roots.toFinset)
  have hbad_card : bad.card ≤ 6 * t ^ 2 := by
    have h1 : (Finset.univ.biUnion fun k : Fin t => (pA k).roots.toFinset).card ≤ 2 * t ^ 2 := by
      calc (Finset.univ.biUnion fun k : Fin t => (pA k).roots.toFinset).card
          ≤ ∑ k : Fin t, (pA k).roots.toFinset.card := Finset.card_biUnion_le
        _ ≤ ∑ _k : Fin t, (2 * t) := Finset.sum_le_sum fun k _ => hpA_card k
        _ = 2 * t ^ 2 := by simp [Finset.sum_const]; ring
    have h2 : (Finset.univ.biUnion fun k : Fin t => (pB k).roots.toFinset).card ≤ 4 * t ^ 2 := by
      calc (Finset.univ.biUnion fun k : Fin t => (pB k).roots.toFinset).card
          ≤ ∑ k : Fin t, (pB k).roots.toFinset.card := Finset.card_biUnion_le
        _ ≤ ∑ _k : Fin t, (4 * t) := Finset.sum_le_sum fun k _ => hpB_card k
        _ = 4 * t ^ 2 := by simp [Finset.sum_const]; ring
    calc bad.card
        ≤ (Finset.univ.biUnion fun k : Fin t => (pA k).roots.toFinset).card +
          (Finset.univ.biUnion fun k : Fin t => (pB k).roots.toFinset).card :=
          Finset.card_union_le _ _
      _ ≤ 2 * t ^ 2 + 4 * t ^ 2 := Nat.add_le_add h1 h2
      _ = 6 * t ^ 2 := by ring
  have hdiff_pos : 0 < (gpoly.roots.toFinset \ bad).card := by
    have hle := Finset.card_sdiff_add_card_inter gpoly.roots.toFinset bad
    have hinter : (gpoly.roots.toFinset ∩ bad).card ≤ bad.card :=
      Finset.card_le_card Finset.inter_subset_right
    omega
  obtain ⟨ζ, hζ_mem⟩ := Finset.card_pos.mp hdiff_pos
  rw [Finset.mem_sdiff, Multiset.mem_toFinset] at hζ_mem
  obtain ⟨hζ_root, hζ_not_bad⟩ := hζ_mem
  have hζ_pow_m : ζ ^ m = 1 := by
    have hev : gpoly.eval ζ = 0 := (Polynomial.mem_roots (by
      intro h0
      have := hg_deg
      rw [h0, Polynomial.natDegree_zero] at this
      omega)).mp hζ_root
    simp [gpoly, fpoly, sub_eq_zero] at hev
    exact hev
  have hζ_pow_q2 : ζ ^ (q - 2) = 1 := by
    obtain ⟨c, hc⟩ := hm_dvd
    rw [hc, pow_mul, hζ_pow_m, one_pow]
  have hζ_pow_q1 : ζ ^ (q - 1) = ζ := by
    have h1 : q - 1 = (q - 2) + 1 := by omega
    rw [h1, pow_succ, hζ_pow_q2, one_mul]
  have hζ_pow_q : ζ ^ q = ζ ^ 2 := by
    have h1 : q = (q - 2) + 2 := by omega
    rw [h1, pow_add, hζ_pow_q2, one_mul]
  let φ : OMA.S_mo_63828.P F (2 * t) →+* K :=
    MvPolynomial.eval₂Hom iFK (fun ij : Fin (2 * t) × Fin (2 * t) => if ij.1 = ij.2 then ζ else 0)
  have hI_le_ker : OMA.S_mo_63828.I F (2 * t) ≤ RingHom.ker φ := by
    unfold OMA.S_mo_63828.I
    rw [Ideal.span_le]
    rintro _ ⟨ij, rfl⟩
    rw [SetLike.mem_coe, RingHom.mem_ker]
    change φ (MvPolynomial.X ij ^ (q - 1) - MvPolynomial.X ij) = 0
    simp only [map_sub, map_pow, φ, MvPolynomial.eval₂Hom_X']
    split_ifs
    · rw [hζ_pow_q1, sub_self]
    · rw [zero_pow (by omega), sub_self]
  have hpA_ne : ∀ k : Fin t, (pA k).eval ζ ≠ 0 := by
    intro k hk
    have hne : pA k ≠ 0 := by
      have hm : (pA k).Monic := (Matrix.charpoly_monic (A k)).map iFK
      exact hm.ne_zero
    have hmem : ζ ∈ (pA k).roots.toFinset :=
      Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hne).mpr hk)
    exact hζ_not_bad (Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨k, Finset.mem_univ k, hmem⟩))
  have hpB_ne : ∀ k : Fin t, (pB k).eval ζ ≠ 0 := by
    intro k hk
    have ht_pos : 0 < t := Nat.pos_of_ne_zero (by intro ht0; subst ht0; exact Fin.elim0 k)
    have hne : pB k ≠ 0 := by
      intro h0
      have := hpB_deg k
      rw [h0, Polynomial.natDegree_zero] at this
      omega
    have hmem : ζ ∈ (pB k).roots.toFinset :=
      Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hne).mpr hk)
    exact hζ_not_bad (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨k, Finset.mem_univ k, hmem⟩))
  have hφ_A : ∀ k : Fin t, φ (OMA.S_mo_63828.d (A k)) ≠ 0 := by
    intro k
    change MvPolynomial.eval₂Hom iFK (fun ij : Fin (2 * t) × Fin (2 * t) => if ij.1 = ij.2 then ζ else 0)
      (OMA.S_mo_63828.d (A k)) ≠ 0
    rw [OMA_mo_63828_aux.eval_d_eq_charpoly_eval]
    exact hpA_ne k
  have hφ_B : ∀ k : Fin t, φ (OMA.S_mo_63828.d (B k) ^ (q - 1) - 1) ≠ 0 := by
    intro k
    rw [map_sub, map_pow, map_one, sub_ne_zero]
    intro hpow1
    have hpowq : φ (OMA.S_mo_63828.d (B k)) ^ q = φ (OMA.S_mo_63828.d (B k)) := by
      have h1 : q = (q - 1) + 1 := by omega
      rw [h1, pow_succ, hpow1, one_mul]
    set p := ringChar F
    haveI : CharP F p := ringChar.charP F
    obtain ⟨r, hp_prime, hr⟩ := FiniteField.card F p
    haveI : Fact (Nat.Prime p) := ⟨hp_prime⟩
    haveI : CharP K p := (RingHom.charP_iff_charP iFK p).mp (ringChar.charP F)
    let frob : K →+* K := iterateFrobenius K p (r : ℕ)
    have hfrob_q : ∀ x : K, frob x = x ^ q := by
      intro x
      change x ^ p ^ (r : ℕ) = x ^ Fintype.card F
      rw [hr]
    have hB_pow : φ (OMA.S_mo_63828.d (B k)) ^ q = ((B k).charpoly.map iFK).eval (ζ ^ 2) := by
      rw [← hfrob_q, ← OMA_mo_63828_aux.eval_d_eq_charpoly_eval iFK (B k) (ζ ^ 2)]
      unfold OMA.S_mo_63828.d
      rw [RingHom.map_det, RingHom.map_det, RingHom.map_det]
      congr 1
      ext a b
      simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, map_sub]
      rw [hfrob_q, hfrob_q]
      simp only [φ, MvPolynomial.eval₂Hom_X', MvPolynomial.eval₂Hom_C]
      have hfix : (iFK (B k a b)) ^ q = iFK (B k a b) := by
        rw [← map_pow, FiniteField.pow_card]
      rw [hfix]
      split_ifs
      · rw [hζ_pow_q]
      · rw [zero_pow (by omega)]
    have hev_pB : (pB k).eval ζ =
        ((B k).charpoly.map iFK).eval (ζ ^ 2) - ((B k).charpoly.map iFK).eval ζ := by
      simp only [pB, Polynomial.map_sub, Polynomial.eval_sub, Polynomial.map_comp,
        Polynomial.map_pow, Polynomial.map_X, Polynomial.eval_comp, Polynomial.eval_pow,
        Polynomial.eval_X]
    apply hpB_ne k
    rw [hev_pB, ← hB_pow, hpowq]
    have hφB_eq : φ (OMA.S_mo_63828.d (B k)) = ((B k).charpoly.map iFK).eval ζ :=
      OMA_mo_63828_aux.eval_d_eq_charpoly_eval iFK (B k) ζ
    rw [hφB_eq, sub_self]
  intro hmem
  have hzero : φ ((∏ k, OMA.S_mo_63828.d (A k)) *
      (∏ k, (OMA.S_mo_63828.d (B k) ^ (q - 1) - 1))) = 0 := hI_le_ker hmem
  rw [map_mul, map_prod, map_prod] at hzero
  have hne : (∏ k, φ (OMA.S_mo_63828.d (A k))) *
      (∏ k, φ (OMA.S_mo_63828.d (B k) ^ (q - 1) - 1)) ≠ 0 := by
    refine mul_ne_zero ?_ ?_
    · exact Finset.prod_ne_zero_iff.mpr fun k _ => hφ_A k
    · exact Finset.prod_ne_zero_iff.mpr fun k _ => hφ_B k
  exact hne hzero
