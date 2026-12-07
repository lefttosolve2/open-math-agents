import FormalConjectures.ErdosProblems.«1041»
import Mathlib.Analysis.Complex.OpenMapping
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.MeanInequalities
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.RingTheory.Polynomial.Resultant.Basic

open scoped BigOperators Matrix ComplexConjugate ComplexOrder
open Finset Matrix Polynomial Set

private lemma OMA.vandermonde_norm_bound {n : ℕ} (hn : 2 ≤ n) (r : Fin n → ℂ) (hr : ∀ i, ‖r i‖ < 1) :
    ‖(vandermonde r).det‖ ^ 2 < (n : ℝ) ^ n := by
  classical
  let V := vandermonde r; let G := V * Vᴴ
  have hG := posSemidef_self_mul_conjTranspose V
  let e := hG.isHermitian.eigenvalues
  have he i : 0 ≤ e i := hG.eigenvalues_nonneg i
  have hnR : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have htrace : ∑ i, e i < (n : ℝ) * n := by
    have ht := congrArg Complex.re hG.isHermitian.trace_eq_sum_eigenvalues
    change (∑ i, G i i).re = (∑ i, (e i : ℂ)).re at ht
    simp only [Complex.re_sum, Complex.ofReal_re] at ht; rw [← ht]
    have hrow (i : Fin n) : (G i i).re < n := by
      change (∑ j : Fin n, V i j * star (V i j)).re < n
      simp only [Complex.re_sum, Complex.star_def, Complex.mul_conj, Complex.ofReal_re]
      have hsq : Complex.normSq (r i) < 1 := by rw [← Complex.sq_norm]; nlinarith [norm_nonneg (r i), hr i]
      simpa using sum_lt_sum (s := (univ : Finset (Fin n))) (f := fun j => Complex.normSq (V i j)) (g := fun _ => (1 : ℝ))
        (fun j _ => by simp only [V, vandermonde_apply, map_pow]; exact pow_le_one₀ (Complex.normSq_nonneg _) hsq.le)
        ⟨⟨1, by omega⟩, Finset.mem_univ _, by simpa [V, vandermonde_apply] using hsq⟩
    simpa using sum_lt_sum_of_nonempty (s := (univ : Finset (Fin n))) ⟨⟨0, by omega⟩, mem_univ _⟩ fun i _ => hrow i
  have hdet : ‖V.det‖ ^ 2 = ∏ i, e i := by
    have hd := congrArg Complex.re hG.isHermitian.det_eq_prod_eigenvalues
    change G.det.re = (∏ i, (e i : ℂ)).re at hd
    rw [← Complex.ofReal_prod univ e, Complex.ofReal_re] at hd
    rw [← hd]; simp [G, det_mul, det_conjTranspose, Complex.mul_conj, Complex.sq_norm]
  have ham := Real.geom_mean_le_arith_mean_weighted univ (fun _ : Fin n => (n : ℝ)⁻¹) e
    (fun _ _ => inv_nonneg.2 hnR.le) (by simp [hnR.ne']) fun i _ => he i
  have hgm : (∏ i, e i) ^ (n : ℝ)⁻¹ < (n : ℝ) := by
    rw [← Real.finsetProd_rpow univ e fun i _ => he i]
    exact ham.trans_lt (by rw [← mul_sum, ← div_eq_inv_mul, div_lt_iff₀ hnR]; exact htrace)
  have hpow := Real.rpow_lt_rpow (Real.rpow_nonneg (prod_nonneg fun i _ => he i) _) hgm hnR
  rwa [Real.rpow_inv_rpow (prod_nonneg fun i _ => he i) hnR.ne', Real.rpow_natCast, ← hdet] at hpow

private lemma OMA.prod_index {R M : Type*} [CommMonoid M] (s : Multiset R) (g : R → M) :
    (s.map g).prod = ∏ i : Fin s.toList.length, g (s.toList.get i) := by
  rw [← List.prod_ofFn]; change _ = (List.ofFn (g ∘ s.toList.get)).prod; rw [← List.map_ofFn, List.ofFn_get]; simp

private lemma OMA.small_crit (p : ℂ[X]) (hdeg : 2 ≤ p.natDegree) (hp : p.Monic) (hr : ∀ z ∈ p.roots, ‖z‖ < 1) :
    ∃ z, p.derivative.IsRoot z ∧ ‖p.eval z‖ < 1 := by
  classical
  let L := p.roots.toList; let r : Fin L.length → ℂ := L.get
  have hs := IsAlgClosed.splits p; have hsd := IsAlgClosed.splits p.derivative
  have hL : L.length = p.natDegree := by simpa [L] using hs.natDegree_eq_card_roots.symm
  have hpFact : p = ∏ j, (X - C (r j)) := (hs.eq_prod_roots_of_monic hp).trans (prod_index _ _)
  have hderivBound : ‖(p.roots.map p.derivative.eval).prod‖ < (p.natDegree : ℝ) ^ p.natDegree := by
    rw [prod_index, norm_prod]; change ∏ i, ‖p.derivative.eval (r i)‖ < _
    have hdv (i : Fin L.length) : ‖p.derivative.eval (r i)‖ = (∏ j ∈ Ioi i, ‖r i - r j‖) * ∏ j ∈ Iio i, ‖r i - r j‖ := by
      rw [hpFact, ← mul_prod_erase univ (fun j => X - C (r j)) (mem_univ i)]
      simp only [derivative_mul, derivative_sub, derivative_X, derivative_C, sub_zero, one_mul, eval_add, eval_mul,
        eval_sub, eval_X, eval_C, sub_self, zero_mul, add_zero, eval_prod, norm_prod]
      rw [← Finset.prod_union (Finset.disjoint_left.2 fun j hj hk => (not_lt_of_ge (Finset.mem_Ioi.1 hj).le) (Finset.mem_Iio.1 hk))]
      congr 1; ext j; simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_union, Finset.mem_Ioi, Finset.mem_Iio]; exact ne_iff_lt_or_gt.trans or_comm
    have heq : ∏ i, ‖p.derivative.eval (r i)‖ = ‖(vandermonde r).det‖ ^ 2 := by
      simp_rw [hdv, prod_mul_distrib, det_vandermonde, norm_prod, sq]
      rw [show (∏ i, ∏ j ∈ Iio i, ‖r i - r j‖) = ∏ i, ∏ j ∈ Ioi i, ‖r j - r i‖ from prod_comm' (by simp)]
      congr 1; exact prod_congr rfl fun i _ => prod_congr rfl fun j _ => norm_sub_rev _ _
    rw [heq]; simpa [hL] using vandermonde_norm_bound (hL ▸ hdeg) r fun i => hr _ (Multiset.mem_toList.1 (List.get_mem L i))
  have hid : (p.natDegree : ℝ) ^ p.natDegree * ‖(p.derivative.roots.map p.eval).prod‖ = ‖(p.roots.map p.derivative.eval).prod‖ := by
    calc _ = ‖resultant p.derivative p p.derivative.natDegree p.natDegree‖ := by
          rw [resultant_eq_prod_eval p.derivative p p.natDegree le_rfl hsd, norm_mul, norm_pow,
            leadingCoeff_derivative, hp.leadingCoeff, one_mul, Complex.norm_natCast]
      _ = ‖resultant p p.derivative p.natDegree p.derivative.natDegree‖ := by rw [resultant_comm]; simp [norm_pow]
      _ = _ := by rw [resultant_eq_prod_eval p p.derivative p.derivative.natDegree le_rfl hs, hp.leadingCoeff, one_pow, one_mul]
  by_contra! h
  have hprod : 1 ≤ ‖(p.derivative.roots.map p.eval).prod‖ := by
    rw [prod_index, norm_prod]
    exact one_le_prod fun i _ => h _ ((mem_roots (derivative_ne_zero.2 (by omega))).1 (Multiset.mem_toList.1 (List.get_mem _ i)))
  exact (not_lt_of_ge ((le_mul_of_one_le_right (by positivity) hprod).trans_eq hid)) hderivBound

private lemma OMA.comp_surj (p : ℂ[X]) (hdeg : 0 < p.natDegree) {z : ℂ} (hz : ‖p.eval z‖ < 1) :
    p.eval '' connectedComponentIn {q : ℂ | ‖p.eval q‖ < 1} z = Metric.ball 0 1 := by
  let S := {q : ℂ | ‖p.eval q‖ < 1}; let U := connectedComponentIn S z
  have hUS : U ⊆ S := connectedComponentIn_subset S z
  have hzU : z ∈ U := mem_connectedComponentIn hz
  have hmap : IsOpenMap p.eval := (AnalyticOnNhd.eval_polynomial p).is_constant_or_isOpenMap.resolve_left
    fun ⟨w, heq⟩ => by have : p = C w := Polynomial.funext (by simpa using heq); simp [this] at hdeg
  have himg : p.eval '' U ⊆ Metric.ball 0 1 := fun _ ⟨q, hq, h⟩ => h ▸ by simpa [S, Metric.mem_ball] using hUS hq
  have hpart : closure U ∩ S ⊆ U := ((isConnected_connectedComponentIn_iff.2 (show z ∈ S from hz)).isPreconnected.subset_closure
    (show U ⊆ closure U ∩ S from fun q hq => ⟨subset_closure hq, hUS hq⟩) inter_subset_left).subset_connectedComponentIn ⟨subset_closure hzU, hz⟩ inter_subset_right
  refine Subset.antisymm himg ((convex_ball (0 : ℂ) 1).isPreconnected.subset_of_closure_inter_subset
    (hmap _ (isOpen_lt p.continuous.norm continuous_const).connectedComponentIn) ⟨p.eval z, himg ⟨z, hzU, rfl⟩, ⟨z, hzU, rfl⟩⟩ ?_)
  rintro w ⟨hw1, hw2⟩
  obtain ⟨q, hq, rfl⟩ := p.isClosedMap_eval.closure_image_subset U hw1
  exact ⟨q, hpart ⟨hq, by simpa [S, Metric.mem_ball] using hw2⟩, rfl⟩

theorem OMA.solution : type_of% @Erdos1041.exists_connected_component_contains_two_roots := by
  classical
  intro n p hn hnum hp hr
  let S := {z : ℂ | ‖p.eval z‖ < 1}
  have hdeg : 2 ≤ p.natDegree := hnum ▸ hn
  obtain ⟨z, hdz, hz⟩ := OMA.small_crit p hdeg hp fun z hz => by
    simpa [Metric.mem_ball] using hr (hp.mem_rootSet.2 (by simpa using (mem_roots hp.ne_zero).1 hz))
  let q := p - C (p.eval z)
  have hqdeg : q.natDegree = p.natDegree := natDegree_sub_C
  have hq0 : q ≠ 0 := fun h => by rw [h, natDegree_zero] at hqdeg; omega
  have hqm : 1 < q.rootMultiplicity z := (one_lt_rootMultiplicity_iff_isRoot hq0).2 ⟨by simp [q, IsRoot], by simpa [q] using hdz⟩
  have hqcard : q.roots.toFinset.card < p.natDegree := by
    have hc := (IsAlgClosed.splits q).natDegree_eq_card_roots
    have hl := q.roots.toFinset_card_le; rw [← hc, hqdeg] at hl
    exact lt_of_le_of_ne hl fun he => by
      have := Multiset.nodup_iff_count_le_one.1 (Multiset.toFinset_card_eq_card_iff_nodup.1 (by rw [← hc, hqdeg]; exact he)) z
      rw [count_roots] at this; omega
  by_contra! hno
  have hsmall x (hx : x ∈ S) : (p.roots.filter (· ∈ connectedComponentIn S x)).card < 2 :=
    hno _ (connectedComponentIn_subset _ _) (isConnected_connectedComponentIn_iff.2 hx)
  have hmem x (hx : x ∈ p.roots) : x ∈ S := by change ‖p.eval x‖ < 1; rw [(mem_roots hp.ne_zero).1 hx]; simp
  have hnodup : p.roots.Nodup := Multiset.nodup_iff_count_le_one.2 fun x => by_contra fun hc => by
    have hxS := hmem x (Multiset.count_pos.1 (by omega))
    have := Multiset.count_le_card x (p.roots.filter (· ∈ connectedComponentIn S x))
    rw [Multiset.count_filter_of_pos (mem_connectedComponentIn hxS)] at this
    have := hsmall x hxS; omega
  have hpre (x : p.roots.toFinset) : ∃ y, y ∈ connectedComponentIn S x.1 ∧ p.eval y = p.eval z :=
    (Set.mem_image _ _ _).1 <| (OMA.comp_surj p (by omega) (hmem x.1 (Multiset.mem_toFinset.1 x.2))).symm ▸ (by simpa [Metric.mem_ball] using hz)
  choose g hg using hpre
  let f : p.roots.toFinset → q.roots.toFinset := fun x =>
    ⟨g x, Multiset.mem_toFinset.2 ((mem_roots hq0).2 (by simp [q, IsRoot, (hg x).2]))⟩
  have hf : Function.Injective f := fun x y hxy => Subtype.ext <| by_contra fun hne => by
    have he : g x = g y := congrArg Subtype.val hxy
    have hCS : connectedComponentIn S x.1 = connectedComponentIn S y.1 := by
      rw [connectedComponentIn_eq (hg x).1, he, ← connectedComponentIn_eq (hg y).1]
    have hxS := hmem x.1 (Multiset.mem_toFinset.1 x.2); have hyS := hmem y.1 (Multiset.mem_toFinset.1 y.2)
    have hsub : ({x.1, y.1} : Finset ℂ) ⊆ (p.roots.filter (· ∈ connectedComponentIn S x.1)).toFinset := fun t ht => by
      rcases mem_insert.1 ht with rfl | ht
      · exact Multiset.mem_toFinset.2 (Multiset.mem_filter.2 ⟨Multiset.mem_toFinset.1 x.2, mem_connectedComponentIn hxS⟩)
      · rw [mem_singleton.1 ht]; exact Multiset.mem_toFinset.2 (Multiset.mem_filter.2 ⟨Multiset.mem_toFinset.1 y.2, hCS ▸ mem_connectedComponentIn hyS⟩)
    have htwo := (Finset.card_le_card hsub).trans (Multiset.toFinset_card_le _)
    rw [card_pair hne] at htwo; exact (not_lt_of_ge htwo) (hsmall x.1 hxS)
  have hle := card_le_card_of_injective hf
  rw [Multiset.toFinset_card_of_nodup hnodup, ← (IsAlgClosed.splits p).natDegree_eq_card_roots] at hle
  exact (not_lt_of_ge hle) hqcard
