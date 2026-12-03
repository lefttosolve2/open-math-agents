import OMAStatements.S_mo_13437

open Set Filter Topology Cardinal
open scoped BigOperators

noncomputable section

namespace Counterexample13437

open Classical

/-- Basis indices include one node for each countable list of tests and integer values. -/
private inductive Index where
  | atom (tag : Set ℝ)
  | test (tag : Set ℝ) (indices : ℕ → Index) (values : ℕ → ℤ)

private def Index.tag : Index → Set ℝ
  | .atom t => t
  | .test t _ _ => t

private def Index.childTags : Index → Set (Set ℝ)
  | .atom _ => ∅
  | .test _ is _ => Set.range fun n => (is n).tag

private theorem Index.childTags_countable (i : Index) : i.childTags.Countable := by
  cases i with
  | atom _ => exact Set.countable_empty
  | test _ is _ => exact Set.countable_range _

private def lookup (i j : Index) : ℤ :=
  match i with
  | .atom _ => 0
  | .test _ is vs => if h : ∃ n, is n = j then vs (Classical.choose h) else 0

private def entry (i j : Index) : ℤ := lookup i j + lookup j i

private theorem entry_comm (i j : Index) : entry i j = entry j i := add_comm _ _

/-- A fresh tag prevents the older nodes from testing the new node in return. -/
private theorem exists_test (s : Set Index) (hs : s.Countable) (g : s → ℤ) :
    ∃ j, ∀ i : s, entry i j = g i := by
  classical
  by_cases he : s.Nonempty
  · let _ : Countable s := hs.to_subtype
    obtain ⟨a, ha⟩ := hs.exists_surjective he
    let forbidden : Set (Set ℝ) := ⋃ i : s, (i : Index).childTags
    have hf : forbidden.Countable := Set.countable_iUnion fun i => Index.childTags_countable i
    obtain ⟨tag, htag⟩ : ∃ tag, tag ∉ forbidden := by
      by_contra! h
      have : Uncountable (Set ℝ) := Cardinal.aleph0_lt_mk_iff.mp (by
        rw [Cardinal.mk_set]
        exact (Cardinal.aleph0_le_mk ℝ).trans_lt (Cardinal.cantor _))
      exact Set.not_countable_univ (show (Set.univ : Set (Set ℝ)).Countable from
        hf.mono (fun x _ => h x))
    let j := Index.test tag (fun n => a n) (fun n => g (a n))
    refine ⟨j, fun i => ?_⟩
    have hleft : lookup i j = 0 := by
      have htag' : j.tag ∉ (i : Index).childTags := fun h =>
        htag (Set.mem_iUnion.2 ⟨i, h⟩)
      generalize hi : (i : Index) = k at htag' ⊢
      cases k with
      | atom _ => rfl
      | test _ is _ =>
        have hn : ¬ ∃ n, is n = j := by
          rintro ⟨n, hn⟩
          exact htag' ⟨n, congrArg Index.tag hn⟩
        simp only [lookup, dif_neg hn]
    have hr : ∃ n : ℕ, (a n : Index) = i := by
      obtain ⟨n, hn⟩ := ha i
      exact ⟨n, congrArg Subtype.val hn⟩
    have hright : lookup j i = g i := by
      change (if h : ∃ n : ℕ, (a n : Index) = i then g (a (Classical.choose h)) else 0) = g i
      rw [dif_pos hr, Subtype.ext (Classical.choose_spec hr)]
    exact (congrArg₂ (· + ·) hleft hright).trans (zero_add _)
  · refine ⟨Index.atom ∅, fun i => (he ⟨i, i.property⟩).elim⟩

private abbrev V := Index →₀ ℝ

private def evalLinear (g : Index → ℝ) : V →ₗ[ℝ] ℝ :=
  Finsupp.linearCombination ℝ g

private def B : LinearMap.BilinForm ℝ V :=
  Finsupp.linearCombination ℝ (fun i => evalLinear fun j => (entry i j : ℝ))

private theorem eval_apply (g : Index → ℝ) (x : V) :
    evalLinear g x = ∑ i ∈ x.support, x i * g i := by
  simp only [evalLinear, Finsupp.linearCombination_apply, Finsupp.sum, smul_eq_mul]

private theorem form_apply (x y : V) :
    B x y = ∑ i ∈ x.support, x i * (∑ j ∈ y.support, y j * (entry i j : ℝ)) := by
  simp only [B, Finsupp.linearCombination_apply, Finsupp.sum, LinearMap.sum_apply,
    LinearMap.smul_apply, smul_eq_mul, eval_apply]

private theorem form_symm (x y : V) : B x y = B y x := by
  simp only [form_apply, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro i _
  rw [entry_comm i j, mul_left_comm]

private theorem test_apply {s : Set Index} (g : s → ℤ) {j : Index}
    (hj : ∀ i : s, entry i j = g i) (x : V) (hx : (↑x.support : Set Index) ⊆ s) :
    B x (Finsupp.single j 1) =
      ∑ i ∈ x.support, x i * (if h : i ∈ s then (g ⟨i,h⟩ : ℝ) else 0) := by
  classical
  rw [form_apply]
  simp only [Finsupp.support_single j one_ne_zero, Finset.sum_singleton,
    Finsupp.single_eq_same, one_mul]
  exact Finset.sum_congr rfl fun i hi => by
    rw [dif_pos (hx hi), hj ⟨i, hx hi⟩]

private theorem support_set_countable (x : ℕ → V) :
    (⋃ n, (↑(x n).support : Set Index)).Countable :=
  Set.countable_iUnion fun n => (x n).support.finite_toSet.countable

/-- Baire category makes the bound uniform on an open set of integer-valued tests.
Changing a fresh coordinate in that open set then detects each nonzero coefficient. -/
private theorem finite_support_of_bounded (x : ℕ → V)
    (hb : ∀ y, ∃ C : ℝ, ∀ n, B (x n) y ≤ C) :
    (⋃ n, (↑(x n).support : Set Index)).Finite := by
  classical
  let s : Set Index := ⋃ n, (↑(x n).support : Set Index)
  let _ : Countable s := (support_set_countable x).to_subtype
  let L (n : ℕ) (g : s → ℤ) : ℝ :=
    ∑ i ∈ (x n).support, x n i * (if h : i ∈ s then (g ⟨i,h⟩ : ℝ) else 0)
  have hcont (n : ℕ) : Continuous (L n) := by
    apply continuous_finsetSum
    intro i hi
    have hs : i ∈ s := Set.mem_iUnion.2 ⟨n, hi⟩
    simp only [dif_pos hs]
    exact continuous_const.mul ((continuous_of_discreteTopology : Continuous (fun z : ℤ => (z : ℝ))).comp (continuous_apply (⟨i,hs⟩ : s)))
  let bounds (m : ℕ) : Set (s → ℤ) := ⋂ n, (L n) ⁻¹' Set.Iic (m : ℝ)
  have hclosed (m : ℕ) : IsClosed (bounds m) :=
    isClosed_iInter fun n => isClosed_Iic.preimage (hcont n)
  have hcover : ⋃ m, bounds m = Set.univ := by
    apply Set.eq_univ_of_forall
    intro g
    obtain ⟨j, hj⟩ := exists_test s (support_set_countable x) g
    obtain ⟨C, hC⟩ := hb (Finsupp.single j 1)
    obtain ⟨m, hm⟩ := exists_nat_gt C
    refine Set.mem_iUnion.2 ⟨m, Set.mem_iInter.2 fun n => ?_⟩
    exact (le_of_eq (test_apply g hj (x n) (fun k hk => Set.mem_iUnion.2 ⟨n,hk⟩)).symm).trans
      ((hC n).trans hm.le)
  obtain ⟨m,g,hg⟩ := nonempty_interior_of_iUnion_of_closed hclosed hcover
  change s.Finite
  by_contra hn
  let a := (show s.Infinite from hn).natEmbedding s
  have ha (k : ℕ) : ∃ n, (a k : Index) ∈ (x n).support := Set.mem_iUnion.1 (a k).property
  choose n hn using ha
  have hperturb (k : ℕ) : ∃ z : ℤ, (m : ℝ) < L (n k) (Function.update g (a k) z) := by
    let i := (a k : Index)
    have hi : i ∈ (x (n k)).support := hn k
    have hne : x (n k) i ≠ 0 := Finsupp.mem_support_iff.mp hi
    have hformula (z : ℤ) :
        L (n k) (Function.update g (a k) z) =
          x (n k) i * (z : ℝ) +
          ∑ j ∈ (x (n k)).support.erase i,
            x (n k) j * (if h : j ∈ s then (g ⟨j,h⟩ : ℝ) else 0) := by
      unfold L
      rw [← Finset.sum_erase_add _ _ hi, add_comm]
      congr 1
      · simp [i]
      · apply Finset.sum_congr rfl
        intro j hj
        have hj' : j ∈ s := Set.mem_iUnion.2 ⟨n k, (Finset.mem_erase.mp hj).2⟩
        have hja : (⟨j,hj'⟩ : s) ≠ a k :=
          fun e => (Finset.mem_erase.mp hj).1 (congrArg Subtype.val e)
        simp [hj', Function.update_of_ne hja]
    let d := ∑ j ∈ (x (n k)).support.erase i,
      x (n k) j * (if h : j ∈ s then (g ⟨j,h⟩ : ℝ) else 0)
    rcases lt_or_gt_of_ne hne with hneg | hpos
    · obtain ⟨z,hz⟩ := exists_int_lt (((m : ℝ) - d) / x (n k) i)
      have ht := (lt_div_iff_of_neg hneg).1 hz
      exact ⟨z, by rw [hformula]; dsimp [d] at ht; linarith⟩
    · obtain ⟨z,hz⟩ := exists_int_gt (((m : ℝ) - d) / x (n k) i)
      have ht := (div_lt_iff₀ hpos).1 hz
      exact ⟨z, by rw [hformula]; dsimp [d] at ht; linarith⟩
  choose z hz using hperturb
  have ht : Tendsto (fun k => Function.update g (a k) (z k)) atTop (𝓝 g) := by
    rw [tendsto_pi_nhds]
    intro i
    have hne : ∀ᶠ k in atTop, a k ≠ i := by
      by_cases he : ∃ k, a k = i
      · obtain ⟨k, rfl⟩ := he
        filter_upwards [eventually_ne_atTop k] with j hj
        exact fun h => hj (a.injective h)
      · exact Filter.Eventually.of_forall fun k h => he ⟨k,h⟩
    apply tendsto_const_nhds.congr'
    filter_upwards [hne] with k hk
    exact (Function.update_of_ne (Ne.symm hk) _ _).symm
  have hmem : bounds m ∈ 𝓝 g := mem_interior_iff_mem_nhds.mp hg
  obtain ⟨k,hk⟩ := (ht.eventually hmem).exists
  exact (not_lt_of_ge (Set.mem_iInter.1 hk (n k))) (hz k)

private theorem exists_coordinate_test (t : Finset Index) (i : Index) :
    ∃ y : V, ∀ x : V, x.support ⊆ t → B x y = x i := by
  classical
  let g : (↑t : Set Index) → ℤ := fun a => if (a : Index) = i then 1 else 0
  obtain ⟨j,hj⟩ := exists_test (↑t : Set Index) t.finite_toSet.countable g
  refine ⟨Finsupp.single j 1, fun x hx => ?_⟩
  rw [test_apply g hj x (fun a ha => hx ha)]
  calc
    _ = ∑ a ∈ x.support, if a = i then x a else 0 := by
      apply Finset.sum_congr rfl
      intro a ha
      have ht : a ∈ (↑t : Set Index) := hx ha
      by_cases h : a = i
      · subst i
        simp [g, show a ∈ t from ht]
      · simp [g, h]
    _ = x i := by
      rw [Finset.sum_ite_eq']
      split_ifs with h
      · rfl
      · exact (Finsupp.notMem_support_iff.mp h).symm

private theorem B_nondegenerate : B.Nondegenerate := by
  have hleft : B.SeparatingLeft := by
    intro x hx
    ext i
    obtain ⟨y,hy⟩ := exists_coordinate_test x.support i
    exact (hy x (Finset.Subset.refl _)).symm.trans (hx y)
  exact ⟨hleft, fun x hx => hleft x fun y => (form_symm x y).trans (hx y)⟩

private theorem B_cardinal : #ℝ < #V := by
  have hi : Function.Injective (fun t : Set ℝ => Finsupp.single (Index.atom t) (1 : ℝ)) := by
    intro t u h
    by_contra hne
    have ht := congrArg (fun z : V => z (Index.atom t)) h
    simp [Index.atom.injEq, Ne.symm hne] at ht
  exact (by rw [Cardinal.mk_set]; exact Cardinal.cantor _ : #ℝ < #(Set ℝ)).trans_le
    (Cardinal.mk_le_of_injective hi)

private theorem bounded_above_of_cauchy {f : ℕ → ℝ} (hf : CauchySeq f) :
    ∃ C, ∀ n, f n ≤ C := by
  obtain ⟨C,hC⟩ := (Metric.isBounded_iff_subset_ball 0).1 hf.isBounded_range
  refine ⟨C, fun n => (le_abs_self _).trans ?_⟩
  have hn := (Metric.mem_ball.mp (hC (Set.mem_range_self n))).le
  simpa only [Real.dist_eq, sub_zero] using hn

private theorem exists_common_support (x : ℕ → V) (hx : ∀ y : V, CauchySeq fun n => B (x n) y) :
    ∃ t : Finset Index, ∀ n, (x n).support ⊆ t := by
  let h := finite_support_of_bounded x (fun y => bounded_above_of_cauchy (hx y))
  exact ⟨h.toFinset, fun n i hi => h.mem_toFinset.2 (Set.mem_iUnion.2 ⟨n,hi⟩)⟩

private theorem form_apply_of_support {t : Finset Index} {x : V}
    (hx : x.support ⊆ t) (y : V) :
    B x y = ∑ i ∈ t, x i * evalLinear (fun j => (entry i j : ℝ)) y := by
  have hform : B x y = ∑ i ∈ x.support, x i * evalLinear (fun j => (entry i j : ℝ)) y := by
    simp only [form_apply, eval_apply]
  rw [hform]
  exact Finset.sum_subset hx fun i _ hi => by rw [Finsupp.notMem_support_iff.mp hi, zero_mul]

private theorem B_wsc (x : ℕ → V) (hx : ∀ y : V, CauchySeq fun n => B (x n) y) :
    ∃ z : V, ∀ y : V, Tendsto (fun n => B (x n - z) y) atTop (𝓝 0) := by
  classical
  obtain ⟨t,ht⟩ := exists_common_support x hx
  have hlim (i : Index) : ∃ c : ℝ, Tendsto (fun n => x n i) atTop (𝓝 c) := by
    obtain ⟨y,hy⟩ := exists_coordinate_test t i
    apply cauchySeq_tendsto_of_complete
    have hfun : (fun n => x n i) = fun n => B (x n) y := funext fun n => (hy (x n) (ht n)).symm
    rw [hfun]
    exact hx y
  choose c hc using hlim
  let v : Index → ℝ := fun i => if i ∈ t then c i else 0
  let z : V := Finsupp.onFinset t v (by intro i hi; by_contra hn; exact hi (if_neg hn))
  have hz : z.support ⊆ t := Finsupp.support_onFinset_subset
  have hzc (i : Index) (hi : i ∈ t) : z i = c i := by simp [z, v, hi]
  refine ⟨z, fun y => ?_⟩
  have hy : Tendsto (fun n => B (x n) y) atTop (𝓝 (B z y)) := by
    simp only [form_apply_of_support (ht _) y, form_apply_of_support hz y]
    exact tendsto_finsetSum t (fun i hi => (by simpa only [hzc i hi] using
      ((hc i).mul_const ((evalLinear (fun j => (entry i j : ℝ))) y))))
  simpa only [map_sub, LinearMap.sub_apply, sub_self] using hy.sub (tendsto_const_nhds (x := B z y))

private theorem B_dpg (x : ℕ → V) (hx : ∀ y : V, Tendsto (fun n => B (x n) y) atTop (𝓝 0)) :
    Tendsto (fun n => B (x n) (x n)) atTop (𝓝 0) := by
  classical
  obtain ⟨t,ht⟩ := exists_common_support x (fun y => (hx y).cauchySeq)
  have hc (i : Index) : Tendsto (fun n => x n i) atTop (𝓝 0) := by
    obtain ⟨y,hy⟩ := exists_coordinate_test t i
    simpa only [hy _ (ht _)] using hx y
  have he (i : Index) :
      Tendsto (fun n => evalLinear (fun j => (entry i j : ℝ)) (x n)) atTop (𝓝 0) := by
    have hr : ∀ n, evalLinear (fun j => (entry i j : ℝ)) (x n) =
        ∑ j ∈ t, x n j * (entry i j : ℝ) := fun n => by
      rw [eval_apply]
      exact Finset.sum_subset (ht n) fun j _ hj => by
        rw [Finsupp.notMem_support_iff.mp hj, zero_mul]
    simp only [hr]
    simpa only [zero_mul, Finset.sum_const_zero] using
      (tendsto_finsetSum t fun j _ => (hc j).mul_const (entry i j : ℝ))
  simp only [form_apply_of_support (ht _) (x _)]
  simpa only [mul_zero, Finset.sum_const_zero] using
    (tendsto_finsetSum t fun i _ => (hc i).mul (he i))

private theorem exists_small_transcendental (K : Subfield ℝ) [Countable K] :
    ∃ t : ℝ, 0 < t ∧ t < 1 ∧ Transcendental K t := by
  have : Countable (Polynomial K) := Cardinal.mk_le_aleph0_iff.mp
    (Polynomial.cardinalMk_le_max.trans (max_le (Cardinal.mk_le_aleph0_iff.mpr inferInstance) le_rfl))
  let roots : Set ℝ := ⋃ p : Polynomial K, p.rootSet ℝ
  have hroots : roots.Countable := Set.countable_iUnion fun p => (p.rootSet_finite ℝ).countable
  have hsub : ¬ Set.Ioo (0 : ℝ) 1 ⊆ roots := by
    intro h
    have hcard := Cardinal.le_aleph0_iff_set_countable.mpr (hroots.mono h)
    rw [Cardinal.mk_Ioo_real zero_lt_one] at hcard
    exact Cardinal.aleph0_lt_continuum.not_ge hcard
  obtain ⟨t, ht, hn⟩ := Set.not_subset.mp hsub
  refine ⟨t, ht.1, ht.2, transcendental_iff.2 fun p hp => ?_⟩
  by_contra hne
  exact hn (Set.mem_iUnion.2 ⟨p, Polynomial.mem_rootSet.2 ⟨hne,hp⟩⟩)

/-- Integer Gram entries put every pairing sequence with fixed test vectors in a finite
span over the countable field generated by the coefficients of those test vectors. -/
private theorem no_hilbert_embedding :
    ¬ ∃ f : lp (fun _ : ℕ => ℝ) 2 →ₗ[ℝ] V,
      ∀ u v : lp (fun _ : ℕ => ℝ) 2, B (f u) (f v) = inner ℝ u v := by
  classical
  rintro ⟨f,hf⟩
  let x : ℕ → V := fun n => f (lp.single 2 n 1)
  let S : Set ℝ := ⋃ n : ℕ, (x n).support.image (x n)
  have hS : S.Countable := Set.countable_iUnion fun n => ((x n).support.image (x n)).finite_toSet.countable
  let K := Subfield.closure S
  have : Countable K := Cardinal.mk_le_aleph0_iff.mp
    ((Subfield.cardinalMk_closure_le_max S).trans
      (max_le (Cardinal.le_aleph0_iff_set_countable.mpr hS) le_rfl))
  obtain ⟨t,ht0,ht1,htrans⟩ := exists_small_transcendental K
  have hlin : LinearIndependent K (fun n : ℕ => t ^ n) := by
    have hinj := transcendental_iff_injective.mp htrans
    simpa [Function.comp_def, Polynomial.coe_monomial] using
      (Polynomial.basisMonomials K).linearIndependent.map' (Polynomial.aeval t).toLinearMap
        (LinearMap.ker_eq_bot.2 hinj)
  have hsum : Summable fun n : ℕ => ‖t ^ n‖ ^ (2 : ENNReal).toReal := by
    have hsq : t ^ 2 < 1 := by nlinarith
    simpa only [ENNReal.toReal_ofNat, Real.rpow_two, Real.norm_eq_abs,
      abs_of_nonneg (pow_nonneg ht0.le _), ← pow_mul, Nat.mul_comm _ 2] using
      (summable_geometric_of_lt_one (sq_nonneg t) hsq)
  let u : lp (fun _ : ℕ => ℝ) 2 := ⟨fun n => t ^ n, memℓp_gen hsum⟩
  let y := f u
  let T : Set ℝ := y.support.image y
  let U := Submodule.span K T
  let _ : Module.Finite K U := Module.Finite.span_of_finite _ (y.support.image y).finite_toSet
  have heq (n : ℕ) : B y (x n) = t ^ n := by
    rw [form_symm, hf (lp.single 2 n 1) u, lp.inner_single_left, Real.inner_apply, one_mul]
  have hU (n : ℕ) : t ^ n ∈ U := by
    rw [← heq n, form_apply]
    apply U.sum_mem
    intro i hi
    have hcoeff : (∑ j ∈ (x n).support, x n j * (entry i j : ℝ)) ∈ K :=
      K.sum_mem fun j hj => K.mul_mem
        (Subfield.subset_closure (Set.mem_iUnion.2 ⟨n, Finset.mem_image.2 ⟨j,hj,rfl⟩⟩))
        (K.intCast_mem _)
    rw [mul_comm]
    exact U.smul_mem (⟨_, hcoeff⟩ : K)
      (Submodule.subset_span (show y i ∈ T from Finset.mem_image.2 ⟨i,hi,rfl⟩))
  let v (n : ℕ) : U := ⟨t ^ n, hU n⟩
  have hv : LinearIndependent K v := LinearIndependent.of_comp U.subtype hlin
  let _ : Finite ℕ := hv.finite
  exact _root_.not_finite ℕ

end Counterexample13437
open Counterexample13437

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_13437.main) := by
  intro h
  exact no_hilbert_embedding (h V B ⟨form_symm⟩ B_nondegenerate B_wsc B_dpg B_cardinal)
