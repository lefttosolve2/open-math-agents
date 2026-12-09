import OMAStatements.S_mo_383464

namespace OMA.S_mo_383464

open scoped BigOperators
open UniformSpace Filter Topology

private lemma isometry_norm_map {E F : Type*} [NormedField E] [NormedField F]
    (f : E →+* F) (hf : Isometry f) (x : E) : ‖f x‖ = ‖x‖ := by
  simpa [dist_zero_right] using hf.dist_eq x 0

private lemma multiset_pow_card_le_prod {s : Multiset ℝ} {r : ℝ} (hr : 0 ≤ r)
    (hs : ∀ x ∈ s, r ≤ x) : r ^ s.card ≤ s.prod := by
  induction s using Multiset.induction_on with
  | empty => simp
  | @cons a t ih =>
      rw [Multiset.card_cons, Multiset.prod_cons, pow_succ']
      have ha : r ≤ a := hs a (Multiset.mem_cons_self a t)
      have ht : ∀ x ∈ t, r ≤ x := fun x hx => hs x (Multiset.mem_cons_of_mem hx)
      exact mul_le_mul ha (ih ht) (pow_nonneg hr _) (le_trans hr ha)

private lemma norm_multiset_prod_field {E : Type*} [NormedField E] (s : Multiset E) :
    ‖s.prod‖ = (s.map norm).prod := by
  induction s using Multiset.induction_on with
  | empty => simp
  | @cons a t ih => simp [norm_mul, ih]

private lemma denseRange_of_algClosed
    {K A L B : Type*} [Field K] [Field A] [NormedField L] [NormedField B]
    [Algebra K L] [Algebra K A] [Algebra K B] [Algebra L B] [Algebra A B]
    [IsScalarTower K L B] [IsScalarTower K A B]
    [IsAlgClosed A] [IsAlgClosure L B]
    (hKL : DenseRange (algebraMap K L)) (hLB : Isometry (algebraMap L B)) :
    DenseRange (algebraMap A B) := by
  rw [Metric.denseRange_iff]
  intro b ε hε
  have halg : Algebra.IsAlgebraic L B := inferInstance
  let p : Polynomial L := minpoly L b
  have hp_int : IsIntegral L b := (halg.isAlgebraic b).isIntegral
  have hp_monic : p.Monic := minpoly.monic hp_int
  have hp_deg : 0 < p.natDegree := minpoly.natDegree_pos hp_int
  have hp_root : Polynomial.aeval b p = 0 := minpoly.aeval L b
  let d : ℕ := p.natDegree
  let R : ℝ := 1 + ‖b‖
  have hR_pos : 0 < R := by positivity
  have hR_ge : 1 ≤ R := by
    have : 0 ≤ ‖b‖ := norm_nonneg b
    linarith
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hp_deg
  let δ : ℝ := ε ^ d / ((d : ℝ) * R ^ d)
  have hδ : 0 < δ := by positivity
  have hc_ex : ∀ k : Fin d, ∃ c : K, dist (algebraMap K L c) (p.coeff k.val) < δ := by
    intro k
    obtain ⟨c, hc⟩ := Metric.denseRange_iff.mp hKL (p.coeff k.val) δ hδ
    exact ⟨c, by simpa [dist_comm] using hc⟩
  choose c hc using hc_ex
  let tail : Polynomial K := ∑ k : Fin d, Polynomial.C (c k) * Polynomial.X ^ k.val
  have htail_deg : tail.degree < d := by
    refine (Polynomial.degree_lt_iff_coeff_zero tail d).2 ?_
    intro m hm
    simp only [tail, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow]
    refine Finset.sum_eq_zero ?_
    intro k _
    have hne : m ≠ k.val := by omega
    simp [hne]
  let pK : Polynomial K := Polynomial.X ^ d + tail
  have hpK_monic : pK.Monic := Polynomial.monic_X_pow_add htail_deg
  have hpK_deg : pK.natDegree = d := by
    have hlt : tail.degree < (Polynomial.X ^ d : Polynomial K).degree := by
      simpa [Polynomial.degree_X_pow] using htail_deg
    simpa [pK, Polynomial.natDegree_X_pow] using Polynomial.natDegree_add_eq_left_of_degree_lt hlt
  have hpK_coeff_lt : ∀ m (hm : m < d), pK.coeff m = c ⟨m, hm⟩ := by
    intro m hm
    have hm_ne : m ≠ d := Nat.ne_of_lt hm
    simp only [pK, tail, Polynomial.coeff_add, Polynomial.coeff_X_pow, hm_ne, ↓reduceIte,
      zero_add, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow]
    rw [Finset.sum_eq_single ⟨m, hm⟩]
    · simp
    · intro k _ hk
      have hne : m ≠ k.val := fun h => hk (Fin.ext h.symm)
      simp [hne]
    · intro hmem
      exact False.elim (hmem (Finset.mem_univ _))
  let qA : Polynomial A := pK.map (algebraMap K A)
  have hqA_monic : qA.Monic := hpK_monic.map (algebraMap K A)
  have hqA_deg : qA.natDegree = d := by
    rw [hpK_monic.natDegree_map (algebraMap K A), hpK_deg]
  have hqA_splits : qA.Splits := IsAlgClosed.splits qA
  have hqA_prod : qA = (qA.roots.map (fun x => Polynomial.X - Polynomial.C x)).prod := by
    have h := hqA_splits.eq_prod_roots
    rw [hqA_monic.leadingCoeff, map_one, one_mul] at h
    exact h
  have hqA_card : qA.roots.card = d := by
    rw [← hqA_splits.natDegree_eq_card_roots, hqA_deg]
  have h_eval_prod :
      (pK.map (algebraMap K B)).eval b =
        (qA.roots.map (fun x => b - algebraMap A B x)).prod := by
    have hmap : pK.map (algebraMap K B) = qA.map (algebraMap A B) := by
      dsimp [qA]
      rw [Polynomial.map_map, ← IsScalarTower.algebraMap_eq]
    have hqB : qA.map (algebraMap A B) =
        (qA.roots.map (fun x => Polynomial.X - Polynomial.C (algebraMap A B x))).prod := by
      conv_lhs => rw [hqA_prod]
      rw [Polynomial.map_multiset_prod, Multiset.map_map]
      congr 1
      refine Multiset.map_congr rfl ?_
      intro x _
      simp
    rw [hmap, hqB, Polynomial.eval_multiset_prod, Multiset.map_map]
    congr 1
    refine Multiset.map_congr rfl ?_
    intro x _
    simp
  have h_norm_prod :
      ‖(pK.map (algebraMap K B)).eval b‖ =
        (qA.roots.map (fun x => ‖b - algebraMap A B x‖)).prod := by
    rw [h_eval_prod, norm_multiset_prod_field, Multiset.map_map]
    rfl
  let diffL : Polynomial L := pK.map (algebraMap K L) - p
  have hdiffL_coeff_ge : ∀ m, d ≤ m → diffL.coeff m = 0 := by
    intro m hm
    rcases eq_or_lt_of_le hm with rfl | hm_gt
    · have hc1 : (pK.map (algebraMap K L)).coeff d = 1 := by
        rw [Polynomial.coeff_map, show pK.coeff d = 1 from hpK_deg ▸ hpK_monic.leadingCoeff,
          map_one]
      have hc2 : p.coeff d = 1 := hp_monic.leadingCoeff
      dsimp [diffL]
      rw [Polynomial.coeff_sub, hc1, hc2, sub_self]
    · have hc1 : (pK.map (algebraMap K L)).coeff m = 0 := by
        rw [Polynomial.coeff_map, Polynomial.coeff_eq_zero_of_natDegree_lt (hpK_deg ▸ hm_gt),
          map_zero]
      have hc2 : p.coeff m = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt hm_gt
      dsimp [diffL]
      rw [Polynomial.coeff_sub, hc1, hc2, sub_self]
  have hdiffL_deg : diffL.natDegree < d := by
    by_cases h0 : diffL = 0
    · simpa [h0] using hp_deg
    · by_contra hge
      have hm : d ≤ diffL.natDegree := not_lt.mp hge
      exact Polynomial.leadingCoeff_ne_zero.mpr h0 (hdiffL_coeff_ge diffL.natDegree hm)
  have h_eval_diff :
      (pK.map (algebraMap K B)).eval b = (diffL.map (algebraMap L B)).eval b := by
    have hmapKL : pK.map (algebraMap K B) = (pK.map (algebraMap K L)).map (algebraMap L B) := by
      rw [Polynomial.map_map, ← IsScalarTower.algebraMap_eq]
    have hp_eval : (p.map (algebraMap L B)).eval b = 0 := by
      rw [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map] at hp_root
      exact hp_root
    rw [hmapKL]
    dsimp [diffL]
    rw [Polynomial.map_sub, Polynomial.eval_sub, hp_eval, sub_zero]
  have h_norm_lt : ‖(pK.map (algebraMap K B)).eval b‖ < ε ^ d := by
    have hmap_deg : (diffL.map (algebraMap L B)).natDegree < d :=
      lt_of_le_of_lt Polynomial.natDegree_map_le hdiffL_deg
    rw [h_eval_diff, Polynomial.eval_eq_sum_range' hmap_deg]
    calc
      ‖∑ m ∈ Finset.range d, (diffL.map (algebraMap L B)).coeff m * b ^ m‖
          ≤ ∑ m ∈ Finset.range d, ‖(diffL.map (algebraMap L B)).coeff m * b ^ m‖ :=
            norm_sum_le _ _
      _ = ∑ m ∈ Finset.range d, ‖diffL.coeff m‖ * ‖b‖ ^ m := by
            refine Finset.sum_congr rfl ?_
            intro m _
            rw [norm_mul, norm_pow, Polynomial.coeff_map, isometry_norm_map _ hLB]
      _ < ∑ _m ∈ Finset.range d, δ * R ^ d := by
            refine Finset.sum_lt_sum_of_nonempty ⟨0, Finset.mem_range.mpr hp_deg⟩ ?_
            intro m hm
            have hm_lt : m < d := Finset.mem_range.mp hm
            have hdiff_lt : ‖diffL.coeff m‖ < δ := by
              have hcoeff : diffL.coeff m = algebraMap K L (c ⟨m, hm_lt⟩) - p.coeff m := by
                dsimp [diffL]
                rw [Polynomial.coeff_sub, Polynomial.coeff_map, hpK_coeff_lt m hm_lt]
              rw [hcoeff, ← dist_eq_norm]
              exact hc ⟨m, hm_lt⟩
            have hpow_le : ‖b‖ ^ m ≤ R ^ d := by
              calc
                ‖b‖ ^ m ≤ R ^ m := pow_le_pow_left₀ (norm_nonneg b) (by linarith) m
                _ ≤ R ^ d := pow_le_pow_right₀ hR_ge (Nat.le_of_lt hm_lt)
            have hpow_pos : 0 < R ^ d := pow_pos hR_pos d
            exact mul_lt_mul_of_nonneg_of_pos hdiff_lt hpow_le (norm_nonneg _) hpow_pos
      _ = ε ^ d := by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
            dsimp [δ]
            have hd_ne : (d : ℝ) ≠ 0 := ne_of_gt hd_pos
            have hR_ne : R ^ d ≠ 0 := pow_ne_zero d (ne_of_gt hR_pos)
            field_simp [hd_ne, hR_ne]
  by_contra hnot
  have hall : ∀ a : A, ε ≤ dist b (algebraMap A B a) := fun a =>
    not_lt.mp fun hlt => hnot ⟨a, hlt⟩
  have hle : ε ^ d ≤ (qA.roots.map (fun x => ‖b - algebraMap A B x‖)).prod := by
    have hcard : (qA.roots.map (fun x => ‖b - algebraMap A B x‖)).card = d := by
      simpa using hqA_card
    rw [← hcard]
    refine multiset_pow_card_le_prod (le_of_lt hε) ?_
    intro y hy
    rcases Multiset.mem_map.mp hy with ⟨a, _, rfl⟩
    rw [← dist_eq_norm]
    exact hall a
  linarith [h_norm_prod, h_norm_lt, hle]

private lemma surjective_of_dense_isometry
    {E F : Type*} [MetricSpace E] [MetricSpace F] [CompleteSpace E]
    {f : E → F} (hf_iso : Isometry f) (hf_dense : DenseRange f) :
    Function.Surjective f := by
  intro y
  have hx : ∀ n : ℕ, ∃ x : E, dist (f x) y < 1 / ((n : ℝ) + 1) := by
    intro n
    obtain ⟨x, hx⟩ := Metric.denseRange_iff.mp hf_dense y (1 / ((n : ℝ) + 1)) (by positivity)
    exact ⟨x, by simpa [dist_comm] using hx⟩
  choose x hx using hx
  have hlim : Tendsto (fun n => f (x n)) atTop (𝓝 y) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
    refine ⟨N, fun n hn => lt_trans (hx n) ?_⟩
    have hn_le : (N : ℝ) + 1 ≤ (n : ℝ) + 1 := by exact_mod_cast Nat.succ_le_succ hn
    exact lt_of_le_of_lt (one_div_le_one_div_of_le (by positivity) hn_le) hN
  have hcauchy_f : CauchySeq (fun n => f (x n)) := hlim.cauchySeq
  have hcauchy : CauchySeq x := by
    rw [Metric.cauchySeq_iff] at hcauchy_f ⊢
    intro ε hε
    obtain ⟨N, hN⟩ := hcauchy_f ε hε
    refine ⟨N, fun m hm n hn => ?_⟩
    rw [← hf_iso.dist_eq (x m) (x n)]
    exact hN m hm n hn
  obtain ⟨x₀, hx₀⟩ := cauchySeq_tendsto_of_complete hcauchy
  have hlim' : Tendsto (fun n => f (x n)) atTop (𝓝 (f x₀)) :=
    (hf_iso.continuous.continuousAt.tendsto).comp hx₀
  exact ⟨x₀, tendsto_nhds_unique hlim' hlim⟩

private theorem main_proof :
    (∀ {K L B : Type*} [Field K] [NormedField L] [NormedField B] [CompleteSpace L]
      [Algebra K L] [Algebra K B] [Algebra L B] [IsScalarTower K L B]
      [IsAlgClosed K] [IsAlgClosure L B],
      DenseRange (algebraMap K L) → Isometry (algebraMap L B) → IsAlgClosed L) ∧
    (∀ {K L A B : Type*} [NormedField K] [NormedField L]
    [NormedField A] [NormedField B] [CompleteSpace L]
    [Algebra K L] [Algebra K A] [Algebra K B] [Algebra L B] [Algebra A B]
    [IsScalarTower K L B] [IsScalarTower K A B]
    [IsAlgClosure K A] [IsAlgClosure L B],
    Isometry (algebraMap K L) → DenseRange (algebraMap K L) →
    Isometry (algebraMap K A) → Isometry (algebraMap L B) →
    Isometry (algebraMap A B) →
    DenseRange (algebraMap A B) ∧
      ∃ e : Completion A ≃+* Completion B, Isometry e ∧
        ∀ a : A, e (a : Completion A) = (algebraMap A B a : Completion B)) := by
  constructor
  · intro K L B _ _ _ _ _ _ _ _ _ _ hKL hLB
    have hKB : DenseRange (algebraMap K B) :=
      denseRange_of_algClosed (K := K) (A := K) (L := L) (B := B) hKL hLB
    have hLB_dense : DenseRange (algebraMap L B) := by
      rw [Metric.denseRange_iff]
      intro b ε hε
      obtain ⟨k, hk⟩ := Metric.denseRange_iff.mp hKB b ε hε
      refine ⟨algebraMap K L k, ?_⟩
      simpa [IsScalarTower.algebraMap_apply K L B] using hk
    have hsurj : Function.Surjective (algebraMap L B) :=
      surjective_of_dense_isometry hLB hLB_dense
    let e : L ≃+* B := RingEquiv.ofBijective (algebraMap L B)
      ⟨RingHom.injective _, hsurj⟩
    have hB_closed : IsAlgClosed B := IsAlgClosure.isAlgClosed L
    refine IsAlgClosed.mk fun p => ?_
    have hpB : (p.map e.toRingHom).Splits := IsAlgClosed.splits _
    have hpL : ((p.map e.toRingHom).map e.symm.toRingHom).Splits :=
      hpB.map e.symm.toRingHom
    have hcomp : e.symm.toRingHom.comp e.toRingHom = RingHom.id L := by
      ext x
      exact e.symm_apply_apply x
    simpa [Polynomial.map_map, hcomp] using hpL
  · intro K L A B _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hKL _ hLB hAB_iso
    have : IsAlgClosed A := IsAlgClosure.isAlgClosed K
    have hAB_dense : DenseRange (algebraMap A B) :=
      denseRange_of_algClosed (K := K) (A := A) (L := L) (B := B) hKL hLB
    refine ⟨hAB_dense, ?_⟩
    let f : A →+* B := algebraMap A B
    have hf_cont : Continuous f := hAB_iso.continuous
    let e₁ : Completion A →+* Completion B := Completion.mapRingHom f hf_cont
    have he₁_cont : Continuous e₁ := Completion.continuous_map
    have he₁_iso : Isometry e₁ := by
      refine Isometry.of_dist_eq fun x y => ?_
      refine Completion.induction_on₂ x y ?_ ?_
      · exact isClosed_eq
          (continuous_dist.comp ((he₁_cont.comp continuous_fst).prodMk
            (he₁_cont.comp continuous_snd)))
          continuous_dist
      · intro a₁ a₂
        have h1 : e₁ (a₁ : Completion A) = (f a₁ : Completion B) :=
          Completion.mapRingHom_coe hf_cont a₁
        have h2 : e₁ (a₂ : Completion A) = (f a₂ : Completion B) :=
          Completion.mapRingHom_coe hf_cont a₂
        rw [h1, h2, Completion.dist_eq, Completion.dist_eq]
        exact hAB_iso.dist_eq a₁ a₂
    have he₁_dense : DenseRange e₁ := by
      rw [Metric.denseRange_iff]
      intro y ε hε
      obtain ⟨b, hb⟩ := Metric.denseRange_iff.mp (Completion.denseRange_coe (α := B)) y (ε / 2)
        (half_pos hε)
      obtain ⟨a, ha⟩ := Metric.denseRange_iff.mp hAB_dense b (ε / 2) (half_pos hε)
      refine ⟨(a : Completion A), ?_⟩
      rw [Completion.mapRingHom_coe hf_cont a]
      calc
        dist y ((f a : B) : Completion B)
            ≤ dist y (b : Completion B) + dist (b : Completion B) ((f a : B) : Completion B) :=
              dist_triangle _ _ _
        _ = dist y (b : Completion B) + dist b (f a) := by rw [Completion.dist_eq]
        _ < ε / 2 + ε / 2 := add_lt_add hb ha
        _ = ε := add_halves ε
    have he₁_surj : Function.Surjective e₁ :=
      surjective_of_dense_isometry he₁_iso he₁_dense
    let e : Completion A ≃+* Completion B :=
      RingEquiv.ofBijective e₁ ⟨he₁_iso.injective, he₁_surj⟩
    refine ⟨e, he₁_iso, fun a => Completion.mapRingHom_coe hf_cont a⟩

end OMA.S_mo_383464

theorem OMA.solution : type_of% @OMA.S_mo_383464.main := OMA.S_mo_383464.main_proof
