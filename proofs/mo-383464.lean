import OMAStatements.S_mo_383464

open scoped BigOperators
open UniformSpace Polynomial Filter Topology

private lemma norm_root_le {B : Type*} [NormedField B] {p : Polynomial B}
    (hp : p.Monic) {z : B} (hz : p.eval z = 0) :
    ‖z‖ ≤ 1 + ∑ k ∈ Finset.range p.natDegree, ‖p.coeff k‖ := by
  by_cases hz1 : ‖z‖ ≤ 1
  · have hnn : 0 ≤ ∑ k ∈ Finset.range p.natDegree, ‖p.coeff k‖ :=
      Finset.sum_nonneg fun _ _ => norm_nonneg _
    linarith
  · push Not at hz1
    have hz_pos : 0 < ‖z‖ := by linarith
    have hd_pos : 0 < p.natDegree := by
      by_contra hd0
      have hd : p.natDegree = 0 := by omega
      have hp1 : p = 1 := Polynomial.eq_one_of_monic_natDegree_zero hp hd
      rw [hp1, Polynomial.eval_one] at hz
      exact one_ne_zero hz
    have hsum : z ^ p.natDegree = -∑ k ∈ Finset.range p.natDegree, p.coeff k * z ^ k := by
      rw [Polynomial.eval_eq_sum_range, Finset.sum_range_succ, hp.coeff_natDegree, one_mul] at hz
      exact eq_neg_of_add_eq_zero_right hz
    have hnorm : ‖z‖ ^ p.natDegree ≤
        (∑ k ∈ Finset.range p.natDegree, ‖p.coeff k‖) * ‖z‖ ^ (p.natDegree - 1) := by
      rw [← norm_pow, hsum, norm_neg]
      calc ‖∑ k ∈ Finset.range p.natDegree, p.coeff k * z ^ k‖
          ≤ ∑ k ∈ Finset.range p.natDegree, ‖p.coeff k * z ^ k‖ := norm_sum_le _ _
        _ = ∑ k ∈ Finset.range p.natDegree, ‖p.coeff k‖ * ‖z‖ ^ k := by
            simp_rw [norm_mul, norm_pow]
        _ ≤ ∑ k ∈ Finset.range p.natDegree, ‖p.coeff k‖ * ‖z‖ ^ (p.natDegree - 1) := by
            refine Finset.sum_le_sum fun k hk => ?_
            rw [Finset.mem_range] at hk
            exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hz1.le (by omega)) (norm_nonneg _)
        _ = (∑ k ∈ Finset.range p.natDegree, ‖p.coeff k‖) * ‖z‖ ^ (p.natDegree - 1) := by
            rw [Finset.sum_mul]
    have hpow : ‖z‖ ^ p.natDegree = ‖z‖ * ‖z‖ ^ (p.natDegree - 1) := by
      have : p.natDegree = (p.natDegree - 1) + 1 := by omega
      conv_lhs => rw [this, pow_succ']
    rw [hpow] at hnorm
    have hle : ‖z‖ ≤ ∑ k ∈ Finset.range p.natDegree, ‖p.coeff k‖ :=
      le_of_mul_le_mul_right hnorm (pow_pos hz_pos _)
    linarith

private lemma exists_root_close {B : Type*} [NormedField B] {p : Polynomial B}
    (hp : p.Monic) (hsplit : p.Splits) (hd : 0 < p.natDegree) (x : B) :
    ∃ r : B, p.eval r = 0 ∧ ‖x - r‖ ^ p.natDegree ≤ ‖p.eval x‖ := by
  classical
  have hcard : p.roots.card = p.natDegree := Polynomial.Splits.natDegree_eq_card_roots hsplit |>.symm
  have hprod : p = (p.roots.map (fun r => X - C r)).prod := by
    have h := Polynomial.Splits.eq_prod_roots hsplit
    rwa [hp.leadingCoeff, map_one, one_mul] at h
  have hne : p.roots.toFinset.Nonempty := by
    rw [Multiset.toFinset_nonempty]
    intro h0
    rw [h0, Multiset.card_zero] at hcard
    omega
  obtain ⟨r₀, hr₀_mem, hr₀_min⟩ := Finset.exists_min_image p.roots.toFinset (fun r => ‖x - r‖) hne
  have hr₀_roots : r₀ ∈ p.roots := Multiset.mem_toFinset.mp hr₀_mem
  have hr₀_eval : p.eval r₀ = 0 := (Polynomial.mem_roots hp.ne_zero).mp hr₀_roots
  refine ⟨r₀, hr₀_eval, ?_⟩
  have heval : p.eval x = (p.roots.map (fun r => x - r)).prod := by
    conv_lhs => rw [hprod]
    rw [Polynomial.eval_multiset_prod, Multiset.map_map]
    congr 1; ext r; simp
  have hnorm_prod : ∀ m : Multiset B, ‖m.prod‖ = (m.map norm).prod := fun m =>
    Multiset.induction_on m (by simp) (fun a s ih => by simp [norm_mul, ih])
  rw [heval, hnorm_prod, Multiset.map_map, ← hcard]
  have hprod_le : ∀ m : Multiset B, (∀ r ∈ m, ‖x - r₀‖ ≤ ‖x - r‖) →
      ‖x - r₀‖ ^ m.card ≤ (m.map fun r => ‖x - r‖).prod := by
    intro m
    refine Multiset.induction_on m (by simp) fun a s ih h => ?_
    simp only [Multiset.card_cons, pow_succ', Multiset.map_cons, Multiset.prod_cons]
    exact mul_le_mul (h a (Multiset.mem_cons_self a s))
      (ih fun r hr => h r (Multiset.mem_cons_of_mem hr)) (pow_nonneg (norm_nonneg _) _) (norm_nonneg _)
  exact hprod_le p.roots (fun r hr => hr₀_min r (Multiset.mem_toFinset.mpr hr))

private lemma exists_approx_monic {K L : Type*} [Field K] [NormedField L] [Algebra K L]
    (hdense : DenseRange (algebraMap K L)) (p : Polynomial L) (hp : p.Monic)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ q : Polynomial K, q.Monic ∧ q.natDegree = p.natDegree ∧
      ∀ k < p.natDegree, ‖algebraMap K L (q.coeff k) - p.coeff k‖ < δ := by
  have happrox : ∀ k : ℕ, ∃ c : K, ‖algebraMap K L c - p.coeff k‖ < δ := by
    intro k
    obtain ⟨c, hc⟩ := Metric.denseRange_iff.mp hdense (p.coeff k) δ hδ
    exact ⟨c, by simpa [dist_eq_norm, norm_sub_rev] using hc⟩
  choose c hc using happrox
  let q : Polynomial K := X ^ p.natDegree + ∑ k ∈ Finset.range p.natDegree, monomial k (c k)
  have hsum_deg : (∑ k ∈ Finset.range p.natDegree, monomial k (c k)).degree < (p.natDegree : WithBot ℕ) := by
    rw [Polynomial.degree_lt_iff_coeff_zero]
    intro m hm
    rw [Polynomial.finsetSum_coeff]
    apply Finset.sum_eq_zero
    intro k hk
    rw [Finset.mem_range] at hk
    rw [Polynomial.coeff_monomial, if_neg (by omega)]
  have hq_monic : q.Monic := Polynomial.monic_X_pow_add hsum_deg
  have hq_deg : q.natDegree = p.natDegree := (Polynomial.natDegree_add_eq_left_of_degree_lt (by simpa [Polynomial.degree_X_pow] using hsum_deg)).trans (Polynomial.natDegree_X_pow _)
  refine ⟨q, hq_monic, hq_deg, fun k hk => ?_⟩
  have hcoeff : q.coeff k = c k := by
    dsimp [q]
    rw [Polynomial.coeff_add, Polynomial.coeff_X_pow, if_neg (by omega), zero_add,
      Polynomial.finsetSum_coeff]
    rw [Finset.sum_eq_single k]
    · simp [Polynomial.coeff_monomial]
    · intro j _ hjk; simp [Polynomial.coeff_monomial, hjk]
    · intro hnot; exact (hnot (Finset.mem_range.mpr hk)).elim
  rw [hcoeff]
  exact hc k

private lemma eval_sub_bound {B : Type*} [NormedField B] {p q : Polynomial B}
    (hp : p.Monic) (hq : q.Monic) (hdeg : q.natDegree = p.natDegree)
    {δ : ℝ} (hcoeff : ∀ k < p.natDegree, ‖q.coeff k - p.coeff k‖ ≤ δ) (x : B) :
    ‖q.eval x - p.eval x‖ ≤ δ * ∑ k ∈ Finset.range p.natDegree, ‖x‖ ^ k := by
  have hsub : q.eval x - p.eval x =
      ∑ k ∈ Finset.range p.natDegree, (q.coeff k - p.coeff k) * x ^ k := by
    have hq1 : q.coeff p.natDegree = 1 := hdeg ▸ hq.coeff_natDegree
    rw [Polynomial.eval_eq_sum_range, Polynomial.eval_eq_sum_range, hdeg,
      Finset.sum_range_succ, Finset.sum_range_succ, hq1, hp.coeff_natDegree,
      one_mul]
    have hrhs : (∑ k ∈ Finset.range p.natDegree, (q.coeff k - p.coeff k) * x ^ k) =
        (∑ k ∈ Finset.range p.natDegree, q.coeff k * x ^ k) -
        ∑ k ∈ Finset.range p.natDegree, p.coeff k * x ^ k := by
      rw [← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl; intro k _; ring
    rw [hrhs]; ring
  rw [hsub]
  calc ‖∑ k ∈ Finset.range p.natDegree, (q.coeff k - p.coeff k) * x ^ k‖
      ≤ ∑ k ∈ Finset.range p.natDegree, ‖(q.coeff k - p.coeff k) * x ^ k‖ := norm_sum_le _ _
    _ = ∑ k ∈ Finset.range p.natDegree, ‖q.coeff k - p.coeff k‖ * ‖x‖ ^ k := by
        simp_rw [norm_mul, norm_pow]
    _ ≤ ∑ k ∈ Finset.range p.natDegree, δ * ‖x‖ ^ k := by
        refine Finset.sum_le_sum fun k hk => ?_
        rw [Finset.mem_range] at hk
        exact mul_le_mul_of_nonneg_right (hcoeff k hk) (by positivity)
    _ = δ * ∑ k ∈ Finset.range p.natDegree, ‖x‖ ^ k := by rw [Finset.mul_sum]

theorem OMA.solution : type_of% @OMA.S_mo_383464.main := by
  constructor
  · -- Part 1: L is algebraically closed
    classical
    intro K L B _ _ _ _ _ _ _ _ _ _ hdense hisoLB
    refine IsAlgClosed.of_exists_root L fun p hp hp_irr => ?_
    have hd_pos : 0 < p.natDegree := by
      by_contra hd0
      have hd : p.natDegree = 0 := by omega
      exact hp_irr.not_isUnit (by rw [Polynomial.eq_one_of_monic_natDegree_zero hp hd]; exact isUnit_one)
    set d := p.natDegree
    have hseq : ∀ n : ℕ, ∃ q : Polynomial K, q.Monic ∧ q.natDegree = d ∧
        ∀ k < d, ‖algebraMap K L (q.coeff k) - p.coeff k‖ < 1 / ((n : ℝ) + 1) :=
      fun n => exists_approx_monic hdense p hp (by positivity)
    choose q hq_monic hq_deg hq_approx using hseq
    have hrootK : ∀ n : ℕ, ∃ z : K, (q n).eval z = 0 := by
      intro n
      have hdeg : (q n).degree ≠ 0 := by
        rw [Polynomial.degree_eq_natDegree (hq_monic n).ne_zero, hq_deg n]
        exact_mod_cast hd_pos.ne'
      exact IsAlgClosed.exists_root (q n) hdeg
    choose z hz using hrootK
    set R : ℝ := 1 + ∑ k ∈ Finset.range d, (‖p.coeff k‖ + 1)
    have hR_nn : 0 ≤ R := by
      dsimp [R]
      have : 0 ≤ ∑ k ∈ Finset.range d, (‖p.coeff k‖ + 1) :=
        Finset.sum_nonneg fun _ _ => by positivity
      linarith
    have hz_bound : ∀ n : ℕ, ‖algebraMap K B (z n)‖ ≤ R := by
      intro n
      have hmap_monic : ((q n).map (algebraMap K B)).Monic := (hq_monic n).map _
      have hmap_eval : ((q n).map (algebraMap K B)).eval (algebraMap K B (z n)) = 0 := by
        rw [Polynomial.eval_map, Polynomial.eval₂_hom, hz n, map_zero]
      have hle := norm_root_le hmap_monic hmap_eval
      have hmap_deg : ((q n).map (algebraMap K B)).natDegree = d := by
        rw [Polynomial.natDegree_map_eq_of_injective (algebraMap K B).injective, hq_deg n]
      rw [hmap_deg] at hle
      refine hle.trans ?_
      dsimp [R]
      gcongr with k hk
      rw [Finset.mem_range] at hk
      rw [Polynomial.coeff_map, IsScalarTower.algebraMap_apply K L B,
        hisoLB.norm_map_of_map_zero (map_zero _)]
      have htri := norm_le_norm_sub_add (algebraMap K L ((q n).coeff k)) (p.coeff k)
      have h1 : 1 / ((n : ℝ) + 1) ≤ 1 := by
        rw [div_le_one (by positivity)]; linarith
      linarith [hq_approx n k hk]
    set pB : Polynomial B := p.map (algebraMap L B)
    have hpB_monic : pB.Monic := hp.map _
    have hpB_deg : pB.natDegree = d :=
      Polynomial.natDegree_map_eq_of_injective (algebraMap L B).injective p
    have : IsAlgClosed B := IsAlgClosure.isAlgClosed L
    have hpB_split : pB.Splits := IsAlgClosed.splits pB
    have hclose : ∀ n : ℕ, ∃ r ∈ pB.roots.toFinset,
        ‖algebraMap K B (z n) - r‖ ^ d ≤ (1 / ((n : ℝ) + 1)) * ∑ k ∈ Finset.range d, R ^ k := by
      intro n
      obtain ⟨r, hr_eval, hr_le⟩ :=
        exists_root_close hpB_monic hpB_split (hpB_deg.symm ▸ hd_pos) (algebraMap K B (z n))
      rw [hpB_deg] at hr_le
      refine ⟨r, Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hpB_monic.ne_zero).mpr hr_eval), ?_⟩
      refine hr_le.trans ?_
      have hqB_zero : ((q n).map (algebraMap K B)).eval (algebraMap K B (z n)) = 0 := by
        rw [Polynomial.eval_map, Polynomial.eval₂_hom, hz n, map_zero]
      have hdiff_eq : ‖pB.eval (algebraMap K B (z n))‖ =
          ‖((q n).map (algebraMap K B)).eval (algebraMap K B (z n)) -
            pB.eval (algebraMap K B (z n))‖ := by
        rw [hqB_zero, zero_sub, norm_neg]
      rw [hdiff_eq]
      have hqB_monic : ((q n).map (algebraMap K B)).Monic := (hq_monic n).map _
      have hqB_deg : ((q n).map (algebraMap K B)).natDegree = pB.natDegree := by
        rw [Polynomial.natDegree_map_eq_of_injective (algebraMap K B).injective, hq_deg n, hpB_deg]
      have hbound := eval_sub_bound hpB_monic hqB_monic hqB_deg (δ := 1 / ((n : ℝ) + 1))
        (fun k hk => by
          rw [hpB_deg] at hk
          rw [Polynomial.coeff_map, Polynomial.coeff_map, IsScalarTower.algebraMap_apply K L B,
            ← map_sub, hisoLB.norm_map_of_map_zero (map_zero _)]
          exact (hq_approx n k hk).le) (algebraMap K B (z n))
      rw [hpB_deg] at hbound
      refine hbound.trans ?_
      gcongr with k _
      exact hz_bound n
    choose r hr_mem hr_le using hclose
    have hinf : ∃ r₀ ∈ pB.roots.toFinset, {n : ℕ | r n = r₀}.Infinite := by
      have hunion : (Set.univ : Set ℕ) ⊆ ⋃ r₀ ∈ pB.roots.toFinset, {n : ℕ | r n = r₀} := by
        intro n _; exact Set.mem_biUnion (hr_mem n) rfl
      by_contra hall
      push Not at hall
      have hfin : (⋃ r₀ ∈ pB.roots.toFinset, {n : ℕ | r n = r₀}).Finite :=
        pB.roots.toFinset.finite_toSet.biUnion fun r₀ hr₀ => hall r₀ hr₀
      exact Set.infinite_univ (hfin.subset hunion)
    obtain ⟨r₀, hr₀_mem, hr₀_inf⟩ := hinf
    set φ : ℕ → ℕ := Nat.nth (fun n => r n = r₀)
    have hφ_mem : ∀ k : ℕ, r (φ k) = r₀ := fun k => Nat.nth_mem_of_infinite hr₀_inf k
    have hφ_strict : StrictMono φ := Nat.nth_strictMono hr₀_inf
    have htendB : Tendsto (fun k => algebraMap K B (z (φ k))) atTop (𝓝 r₀) := by
      rw [tendsto_iff_norm_sub_tendsto_zero]
      have hpow_lim : Tendsto (fun k => ‖algebraMap K B (z (φ k)) - r₀‖ ^ d) atTop (𝓝 0) := by
        have hconst : Tendsto (fun k : ℕ => (1 / ((φ k : ℝ) + 1)) * ∑ j ∈ Finset.range d, R ^ j)
            atTop (𝓝 0) := by
          have h1 : Tendsto (fun k : ℕ => (1 : ℝ) / ((φ k : ℝ) + 1)) atTop (𝓝 0) :=
            (tendsto_one_div_add_atTop_nhds_zero_nat).comp hφ_strict.tendsto_atTop
          simpa using h1.mul_const (∑ j ∈ Finset.range d, R ^ j)
        refine squeeze_zero (fun k => by positivity) (fun k => ?_) hconst
        simpa [hφ_mem k] using hr_le (φ k)
      have hroot := (Real.continuous_rpow_const (by positivity : (0 : ℝ) ≤ (d : ℝ)⁻¹)).continuousAt.tendsto.comp hpow_lim
      have h0 : (0 : ℝ) ^ ((d : ℝ)⁻¹) = 0 := Real.zero_rpow (inv_ne_zero (by positivity))
      rw [h0] at hroot
      refine hroot.congr fun k => ?_
      dsimp only [Function.comp_apply]
      rw [← Real.rpow_natCast, ← Real.rpow_mul (norm_nonneg _),
        mul_inv_cancel₀ (by positivity), Real.rpow_one]
    have hcauchyB : CauchySeq (fun k => algebraMap L B (algebraMap K L (z (φ k)))) := by
      have hrew : (fun k => algebraMap L B (algebraMap K L (z (φ k)))) =
          fun k => algebraMap K B (z (φ k)) := by
        funext k; exact (IsScalarTower.algebraMap_apply K L B _).symm
      rw [hrew]
      exact htendB.cauchySeq
    have hcauchyL : CauchySeq (fun k => algebraMap K L (z (φ k))) :=
      Metric.cauchySeq_iff.mpr fun ε hε => by
        obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hcauchyB ε hε
        exact ⟨N, fun m hm n hn => by simpa [hisoLB.dist_eq] using hN m hm n hn⟩
    obtain ⟨l, hl⟩ := CompleteSpace.complete hcauchyL
    have hlB : Tendsto (fun k => algebraMap K B (z (φ k))) atTop (𝓝 (algebraMap L B l)) := by
      have h := hisoLB.continuous.continuousAt.tendsto.comp hl
      simpa [Function.comp_def, ← IsScalarTower.algebraMap_apply K L B] using h
    have heq : algebraMap L B l = r₀ := tendsto_nhds_unique hlB htendB
    have hr₀_eval : pB.eval r₀ = 0 :=
      (Polynomial.mem_roots hpB_monic.ne_zero).mp (Multiset.mem_toFinset.mp hr₀_mem)
    refine ⟨l, ?_⟩
    apply (algebraMap L B).injective
    rw [map_zero, ← Polynomial.eval₂_hom, ← Polynomial.eval_map, heq]
    exact hr₀_eval
  · -- Part 2: DenseRange (algebraMap A B) and isometric RingEquiv Completion A ≃+* Completion B
    classical
    intro K L A B _ _ _ _ _ _ _ _ _ _ _ _ _ _ hisoKL hdenseKL hisoKA hisoLB hisoAB
    have hdenseAB : DenseRange (algebraMap A B) := by
      rw [Metric.denseRange_iff]
      intro β ε hε
      have halg : IsIntegral L β := Algebra.IsIntegral.isIntegral β
      set p : Polynomial L := minpoly L β
      have hp : p.Monic := minpoly.monic halg
      have hd_pos : 0 < p.natDegree := minpoly.natDegree_pos halg
      set d := p.natDegree
      set S : ℝ := 1 + ∑ k ∈ Finset.range d, ‖β‖ ^ k
      have hS_pos : 0 < S := by
        dsimp [S]
        have : 0 ≤ ∑ k ∈ Finset.range d, ‖β‖ ^ k := Finset.sum_nonneg fun _ _ => by positivity
        linarith
      set δ : ℝ := ε ^ d / S
      have hδ_pos : 0 < δ := by positivity
      obtain ⟨q, hq_monic, hq_deg, hq_approx⟩ := exists_approx_monic hdenseKL p hp hδ_pos
      have : IsAlgClosed A := IsAlgClosure.isAlgClosed K
      have hqA_split : (q.map (algebraMap K A)).Splits := IsAlgClosed.splits _
      have hqA_monic : (q.map (algebraMap K A)).Monic := hq_monic.map _
      have hqA_deg : (q.map (algebraMap K A)).natDegree = d := by
        rw [Polynomial.natDegree_map_eq_of_injective (algebraMap K A).injective, hq_deg]
      have hqB_eq : q.map (algebraMap K B) = (q.map (algebraMap K A)).map (algebraMap A B) := by
        rw [Polynomial.map_map, ← IsScalarTower.algebraMap_eq K A B]
      have hqB_monic : (q.map (algebraMap K B)).Monic := hq_monic.map _
      have hqB_deg : (q.map (algebraMap K B)).natDegree = d := by
        rw [Polynomial.natDegree_map_eq_of_injective (algebraMap K B).injective, hq_deg]
      have hqB_split : (q.map (algebraMap K B)).Splits := by
        rw [hqB_eq]; exact hqA_split.map (algebraMap A B)
      obtain ⟨r, hr_eval, hr_le⟩ :=
        exists_root_close hqB_monic hqB_split (hqB_deg.symm ▸ hd_pos) β
      rw [hqB_deg] at hr_le
      -- Show r is in range (algebraMap A B) because q.map (algebraMap K A) splits over A
      have hr_mem_A : ∃ a : A, algebraMap A B a = r := by
        have hprodA : q.map (algebraMap K A) =
            ((q.map (algebraMap K A)).roots.map (fun a => X - C a)).prod := by
          have h := Polynomial.Splits.eq_prod_roots hqA_split
          rwa [hqA_monic.leadingCoeff, map_one, one_mul] at h
        have hprodB : q.map (algebraMap K B) =
            ((q.map (algebraMap K A)).roots.map (fun a => X - C (algebraMap A B a))).prod := by
          rw [hqB_eq, hprodA, Polynomial.map_multiset_prod, Multiset.map_map]
          congr 1; ext a; simp
        rw [hprodB, Polynomial.eval_multiset_prod, Multiset.map_map, Multiset.prod_eq_zero_iff] at hr_eval
        obtain ⟨a, _, ha⟩ := Multiset.mem_map.mp hr_eval
        simp only [Function.comp_apply, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C,
          sub_eq_zero] at ha
        exact ⟨a, ha.symm⟩
      obtain ⟨a, rfl⟩ := hr_mem_A
      refine ⟨a, ?_⟩
      have hpB_zero : (p.map (algebraMap L B)).eval β = 0 := by
        rw [Polynomial.eval_map]; exact minpoly.aeval L β
      have hdiff : ‖(q.map (algebraMap K B)).eval β‖ ≤
          δ * ∑ k ∈ Finset.range d, ‖β‖ ^ k := by
        have h1 : ‖(q.map (algebraMap K B)).eval β‖ =
            ‖(q.map (algebraMap K B)).eval β - (p.map (algebraMap L B)).eval β‖ := by
          rw [hpB_zero, sub_zero]
        rw [h1]
        have hpB_monic : (p.map (algebraMap L B)).Monic := hp.map _
        have hpB_deg : (p.map (algebraMap L B)).natDegree = d :=
          Polynomial.natDegree_map_eq_of_injective (algebraMap L B).injective p
        have h := eval_sub_bound hpB_monic hqB_monic (hqB_deg.trans hpB_deg.symm) (δ := δ)
          (fun k hk => by
            rw [hpB_deg] at hk
            rw [Polynomial.coeff_map, Polynomial.coeff_map, IsScalarTower.algebraMap_apply K L B,
              ← map_sub, hisoLB.norm_map_of_map_zero (map_zero _)]
            exact (hq_approx k hk).le) β
        simpa [hpB_deg] using h
      have hlt_pow : ‖β - algebraMap A B a‖ ^ d < ε ^ d := by
        have hstrict : δ * ∑ k ∈ Finset.range d, ‖β‖ ^ k < δ * S :=
          mul_lt_mul_of_pos_left (by dsimp [S]; linarith) hδ_pos
        have hδS : δ * S = ε ^ d := div_mul_cancel₀ _ hS_pos.ne'
        linarith
      rw [dist_eq_norm]
      by_contra hge
      push Not at hge
      have := pow_le_pow_left₀ hε.le hge d
      linarith
    refine ⟨hdenseAB, ?_⟩
    have huc : UniformContinuous (algebraMap A B) := hisoAB.uniformContinuous
    let f : Completion A →+* Completion B := Completion.mapRingHom (algebraMap A B) hisoAB.continuous
    have hf_coe : ∀ a : A, f (a : Completion A) = (algebraMap A B a : Completion B) := fun a =>
      Completion.map_coe huc a
    have hf_iso : Isometry f := by
      refine Isometry.of_dist_eq fun x y => ?_
      change dist (Completion.map (algebraMap A B) x) (Completion.map (algebraMap A B) y) = dist x y
      refine Completion.induction_on₂ x y ?_ fun a b => ?_
      · exact isClosed_eq
          ((Completion.uniformContinuous_map.continuous.comp continuous_fst).dist
            (Completion.uniformContinuous_map.continuous.comp continuous_snd))
          continuous_dist
      · rw [Completion.map_coe huc, Completion.map_coe huc,
          Completion.dist_eq, Completion.dist_eq, hisoAB.dist_eq]
    have hf_surj : Function.Surjective f := by
      have hclosed : IsClosed (Set.range f) := hf_iso.isUniformInducing.isComplete_range.isClosed
      have hdense_f : DenseRange f := by
        have hcomp : DenseRange (fun a : A => (algebraMap A B a : Completion B)) :=
          Completion.denseRange_coe.comp hdenseAB (Completion.continuous_coe B)
        refine hcomp.mono ?_
        rintro _ ⟨a, rfl⟩
        exact ⟨(a : Completion A), hf_coe a⟩
      intro y
      have hy : y ∈ closure (Set.range f) := hdense_f y
      rwa [hclosed.closure_eq] at hy
    let e : Completion A ≃+* Completion B := RingEquiv.ofBijective f ⟨hf_iso.injective, hf_surj⟩
    exact ⟨e, hf_iso, hf_coe⟩
