import OMAStatements.S_mo_453931
import Mathlib

/-!
# Continuity of ordered real roots and Hermitian eigenvalues

Proof of `OMA.S_mo_453931.main` over any topological parameter space `T`.

For a monic degree-`n` polynomial family `p : T → ℂ[X]` whose pointwise evaluations are
continuous and whose roots are all real:
1. Vandermonde inversion at `0, 1, ..., n` shows every coefficient `t ↦ (p t).coeff k` is
   continuous.
2. Locally near any `t₀ : T`, coefficients are uniformly bounded, so Cauchy's root bound traps
   the decreasingly sorted real roots `r t : Fin n → ℝ` inside a compact box `[-R, R]^n`.
3. On the compact Hausdorff subset `K` of antitone tuples in `[-R, R]^n`, the polynomial
   coefficient map `Φ` is continuous and injective (via `Multiset.sort` on `.roots`), hence a
   closed embedding (`Continuous.isClosedEmbedding`), so `r` is continuous at `t₀`.
4. Continuous Hermitian matrix families `a : T → Matrix (Fin n) (Fin n) ℂ` follow immediately
   from `Matrix.eval_charpoly`, `Continuous.matrix_det`, and `Matrix.IsHermitian.charpoly_eq`.
-/

namespace OMA.P_mo_453931

open Polynomial Filter
open scoped Topology

/-- Any complex-polynomial root bound for a monic polynomial of degree `n` with real roots. -/
private lemma real_root_abs_le_of_eq_prod {n : ℕ} {q : ℂ[X]} {x : Fin n → ℝ}
    (hq : q = ∏ i : Fin n, (X - C (x i : ℂ))) (i : Fin n) :
    |x i| ≤ 1 + ∑ k ∈ Finset.range n, ‖q.coeff k‖ := by
  have hmonic : q.Monic := hq ▸ monic_prod_of_monic _ _ (fun _ _ => monic_X_sub_C _)
  have hdeg : q.natDegree = n := by
    rw [hq, natDegree_prod_of_monic _ _ (fun _ _ => monic_X_sub_C _)]
    simp
  have heval0 : q.eval (x i : ℂ) = 0 := by
    rw [hq, eval_prod]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp)
  have hsum : ∑ k ∈ Finset.range (n + 1), q.coeff k * (x i : ℂ) ^ k = 0 := by
    rw [← eval_eq_sum_range' (hdeg.symm ▸ Nat.lt_succ_self n), heval0]
  rw [Finset.sum_range_succ, ← hdeg, coeff_natDegree, hmonic.leadingCoeff, one_mul, hdeg] at hsum
  have hpow_eq : (x i : ℂ) ^ n = - ∑ k ∈ Finset.range n, q.coeff k * (x i : ℂ) ^ k :=
    eq_neg_of_add_eq_zero_right hsum
  have hnorm_le : |x i| ^ n ≤ ∑ k ∈ Finset.range n, ‖q.coeff k‖ * |x i| ^ k := by
    have h1 : ‖(x i : ℂ) ^ n‖ = |x i| ^ n := by simp [Complex.norm_real]
    rw [← h1, hpow_eq, norm_neg]
    refine (norm_sum_le _ _).trans_eq ?_
    refine Finset.sum_congr rfl fun k _ => ?_
    simp [Complex.norm_real]
  have hsum_nonneg : 0 ≤ ∑ k ∈ Finset.range n, ‖q.coeff k‖ :=
    Finset.sum_nonneg fun _ _ => norm_nonneg _
  by_cases hle1 : |x i| ≤ 1
  · linarith
  · have hlt1 : 1 < |x i| := lt_of_not_ge hle1
    have hn_pos : 0 < n := Fin.pos i
    have hpow_le : ∀ k ∈ Finset.range n, |x i| ^ k ≤ |x i| ^ (n - 1) := fun k hk =>
      pow_le_pow_right₀ hlt1.le (Nat.le_pred_of_lt (Finset.mem_range.mp hk))
    have hbound : |x i| ^ n ≤ (∑ k ∈ Finset.range n, ‖q.coeff k‖) * |x i| ^ (n - 1) := by
      refine hnorm_le.trans ?_
      rw [Finset.sum_mul]
      exact Finset.sum_le_sum fun k hk =>
        mul_le_mul_of_nonneg_left (hpow_le k hk) (norm_nonneg _)
    have hmul : |x i| * |x i| ^ (n - 1) ≤ (∑ k ∈ Finset.range n, ‖q.coeff k‖) * |x i| ^ (n - 1) := by
      have hsucc : n = (n - 1) + 1 := (Nat.sub_add_cancel hn_pos).symm
      conv_lhs at hbound => rw [hsucc, pow_succ']
      exact hbound
    have hpos_pow : 0 < |x i| ^ (n - 1) := pow_pos (lt_trans zero_lt_one hlt1) _
    exact (le_of_mul_le_mul_right hmul hpos_pow).trans (by linarith)

/-- Polynomial coefficient map `(∏ i, (X - C (x i : ℂ))).coeff k` is continuous in `x`. -/
private lemma continuous_prod_X_sub_C_coeff {n : ℕ} (s : Finset (Fin n)) (m : ℕ) :
    Continuous (fun x : Fin n → ℝ => (∏ i ∈ s, (X - C (x i : ℂ))).coeff m) := by
  induction s using Finset.induction_on generalizing m with
  | empty => simp [continuous_const]
  | @insert a s ha ih =>
    have hrewrite : ∀ x : Fin n → ℝ,
        (∏ i ∈ insert a s, (X - C (x i : ℂ))).coeff m =
          (match m with | 0 => 0 | k + 1 => (∏ i ∈ s, (X - C (x i : ℂ))).coeff k) -
            (x a : ℂ) * (∏ i ∈ s, (X - C (x i : ℂ))).coeff m := by
      intro x
      rw [Finset.prod_insert ha, sub_mul, coeff_sub, coeff_C_mul]
      cases m with
      | zero => simp
      | succ k => simp [coeff_X_mul]
    simp_rw [hrewrite]
    refine Continuous.sub ?_ ((Complex.continuous_ofReal.comp (continuous_apply a)).mul (ih m))
    cases m with
    | zero => exact continuous_const
    | succ k => exact ih k

/-- Two antitone `Fin n → ℝ` tuples defining the same monic polynomial over `ℂ` are equal. -/
private lemma antitone_eq_of_coeff_eq {n : ℕ} {x y : Fin n → ℝ}
    (hx : Antitone x) (hy : Antitone y)
    (hcoeff : ∀ k : Fin n,
      (∏ i : Fin n, (X - C (x i : ℂ))).coeff k.1 =
        (∏ i : Fin n, (X - C (y i : ℂ))).coeff k.1) :
    x = y := by
  let Px : ℂ[X] := ∏ i : Fin n, (X - C (x i : ℂ))
  let Py : ℂ[X] := ∏ i : Fin n, (X - C (y i : ℂ))
  have hx_monic : Px.Monic := monic_prod_of_monic _ _ (fun _ _ => monic_X_sub_C _)
  have hy_monic : Py.Monic := monic_prod_of_monic _ _ (fun _ _ => monic_X_sub_C _)
  have hx_deg : Px.natDegree = n := by
    rw [show Px = ∏ i : Fin n, (X - C (x i : ℂ)) from rfl,
      natDegree_prod_of_monic _ _ (fun _ _ => monic_X_sub_C _)]
    simp
  have hy_deg : Py.natDegree = n := by
    rw [show Py = ∏ i : Fin n, (X - C (y i : ℂ)) from rfl,
      natDegree_prod_of_monic _ _ (fun _ _ => monic_X_sub_C _)]
    simp
  have hpoly : Px = Py := by
    ext m
    rcases lt_trichotomy m n with hlt | rfl | hgt
    · exact hcoeff ⟨m, hlt⟩
    · rw [← hx_deg, coeff_natDegree, hx_monic.leadingCoeff,
        hx_deg, ← hy_deg, coeff_natDegree, hy_monic.leadingCoeff]
    · rw [coeff_eq_zero_of_natDegree_lt (hx_deg.symm ▸ hgt),
        coeff_eq_zero_of_natDegree_lt (hy_deg.symm ▸ hgt)]
  have hroots_x : Px.roots = Multiset.map (fun i => (x i : ℂ)) Finset.univ.val := by
    dsimp [Px]
    rw [Polynomial.roots_prod]
    · simp
    · simp [Finset.prod_ne_zero_iff, Polynomial.X_sub_C_ne_zero]
  have hroots_y : Py.roots = Multiset.map (fun i => (y i : ℂ)) Finset.univ.val := by
    dsimp [Py]
    rw [Polynomial.roots_prod]
    · simp
    · simp [Finset.prod_ne_zero_iff, Polynomial.X_sub_C_ne_zero]
  have hre : Multiset.map x Finset.univ.val = Multiset.map y Finset.univ.val := by
    have h1 := congrArg (Multiset.map Complex.re ∘ Polynomial.roots) hpoly
    simpa [hroots_x, hroots_y, Function.comp_def] using h1
  have hsort : ∀ z : Fin n → ℝ, Antitone z →
      (Multiset.map z Finset.univ.val).sort (· ≥ ·) = List.ofFn z := by
    intro z hz
    simp_rw [Fin.univ_val_map, Multiset.coe_sort]
    apply List.mergeSort_of_pairwise
    simp_rw [decide_eq_true_eq, ← List.sortedGE_iff_pairwise]
    exact hz.sortedGE_ofFn
  rw [← List.ofFn_inj, ← hsort x hx, ← hsort y hy, hre]

/-- Pointwise evaluation continuity of a fixed-degree real-rooted monic polynomial family
implies continuity of every polynomial coefficient. -/
private lemma continuous_coeff_of_continuous_eval {T : Type} [TopologicalSpace T] (n : ℕ)
    (p : T → ℂ[X])
    (heval : ∀ w : ℂ, Continuous (fun t => (p t).eval w))
    (hdeg : ∀ t, (p t).natDegree ≤ n) (k : Fin (n + 1)) :
    Continuous (fun t => (p t).coeff k.1) := by
  let v : Fin (n + 1) → ℂ := fun i => (i : ℂ)
  let V : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ := Matrix.vandermonde v
  have hv_inj : Function.Injective v := fun i j hij => by
    have hnat : (i : ℕ) = (j : ℕ) := Nat.cast_injective hij
    exact Fin.ext hnat
  have hVdet : V.det ≠ 0 := Matrix.det_vandermonde_ne_zero_iff.mpr hv_inj
  have hVinv : V⁻¹ * V = 1 := Matrix.nonsing_inv_mul V (isUnit_iff_ne_zero.mpr hVdet)
  let c : T → Fin (n + 1) → ℂ := fun t j => (p t).coeff j.1
  have hmul : ∀ t i, (Matrix.mulVec V (c t)) i = (p t).eval (v i) := by
    intro t i
    simp only [Matrix.mulVec, dotProduct, V, Matrix.vandermonde_apply, c]
    have hlt : (p t).natDegree < n + 1 := Nat.lt_succ_of_le (hdeg t)
    rw [eval_eq_sum_range' hlt, ← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun j _ => ?_
    ring
  have hcoeff_eq : ∀ t, (p t).coeff k.1 = ∑ i : Fin (n + 1), V⁻¹ k i * (p t).eval (v i) := by
    intro t
    have hc : c t = Matrix.mulVec V⁻¹ (fun i => (p t).eval (v i)) := by
      have h1 : Matrix.mulVec (V⁻¹ * V) (c t) = c t := by rw [hVinv, Matrix.one_mulVec]
      rw [← h1, ← Matrix.mulVec_mulVec]
      congr 1
      ext i
      exact hmul t i
    exact congrFun hc k
  simp_rw [hcoeff_eq]
  exact continuous_finsetSum _ fun i _ => continuous_const.mul (heval (v i))

private lemma main_poly (T : Type) [TopologicalSpace T] (n : ℕ)
    (p : T → ℂ[X])
    (heval : ∀ w : ℂ, Continuous (fun t => (p t).eval w))
    (hp : ∀ t, ∃ r : Fin n → ℝ, p t = ∏ i, (X - C (r i : ℂ))) :
    ∃ r : T → Fin n → ℝ, Continuous r ∧
      (∀ t, Antitone (r t)) ∧ ∀ t, p t = ∏ i, (X - C (r t i : ℂ)) := by
  let r₀ : T → Fin n → ℝ := fun t => Classical.choose (hp t)
  have hr₀ : ∀ t, p t = ∏ i, (X - C (r₀ t i : ℂ)) := fun t => Classical.choose_spec (hp t)
  let r : T → Fin n → ℝ := fun t i => r₀ t (Tuple.sort (r₀ t) i.rev)
  have hr_anti : ∀ t, Antitone (r t) := by
    intro t i j hij
    exact Tuple.monotone_sort (r₀ t) (Fin.rev_le_rev.mpr hij)
  have hr_prod : ∀ t, p t = ∏ i, (X - C (r t i : ℂ)) := by
    intro t
    rw [hr₀ t]
    let e : Equiv.Perm (Fin n) :=
      ⟨fun i => Tuple.sort (r₀ t) i.rev, fun i => ((Tuple.sort (r₀ t)).symm i).rev,
        fun i => by simp, fun i => by simp⟩
    exact (Fintype.prod_equiv e _ _ (fun _ => rfl)).symm
  have hdeg : ∀ t, (p t).natDegree ≤ n := by
    intro t
    rw [hr_prod t, natDegree_prod_of_monic _ _ (fun _ _ => monic_X_sub_C _)]
    simp
  have hcoeff_cont : ∀ k < n, Continuous (fun t => (p t).coeff k) := by
    intro k hk
    exact continuous_coeff_of_continuous_eval n p heval hdeg ⟨k, Nat.lt_succ_of_lt hk⟩
  refine ⟨r, ?_, hr_anti, hr_prod⟩
  rw [continuous_iff_continuousAt]
  intro t₀
  let M : ℝ := ∑ k ∈ Finset.range n, (‖(p t₀).coeff k‖ + 1)
  let R : ℝ := 1 + M
  let U : Set T := {t | ∀ k ∈ Finset.range n, ‖(p t).coeff k‖ < ‖(p t₀).coeff k‖ + 1}
  have hU_open : IsOpen U := by
    have hUeq : U = ⋂ k ∈ Finset.range n, {t : T | ‖(p t).coeff k‖ < ‖(p t₀).coeff k‖ + 1} := by
      ext t
      simp [U]
    rw [hUeq]
    refine isOpen_biInter_finset fun k hk => ?_
    exact isOpen_lt (continuous_norm.comp (hcoeff_cont k (Finset.mem_range.mp hk))) continuous_const
  have ht₀U : t₀ ∈ U := fun k _ => lt_add_one _
  have hrK : ∀ t ∈ U, ∀ i : Fin n, r t i ∈ Set.Icc (-R) R := by
    intro t ht i
    have hroot := real_root_abs_le_of_eq_prod (hr_prod t) i
    have hsum_le : ∑ k ∈ Finset.range n, ‖(p t).coeff k‖ ≤ M :=
      Finset.sum_le_sum fun k hk => (ht k hk).le
    have habs : |r t i| ≤ R := by linarith
    exact abs_le.mp habs
  let K : Set (Fin n → ℝ) := {x | Antitone x ∧ ∀ i, x i ∈ Set.Icc (-R) R}
  have hK_compact : IsCompact K := by
    have hbox : IsCompact (Set.pi Set.univ fun _ : Fin n => Set.Icc (-R) R) :=
      isCompact_univ_pi fun _ => isCompact_Icc
    have hanti_closed : IsClosed {x : Fin n → ℝ | Antitone x} := by
      have hset : {x : Fin n → ℝ | Antitone x} =
          ⋂ i : Fin n, ⋂ j : Fin n, ⋂ (_ : i ≤ j), {x : Fin n → ℝ | x j ≤ x i} := by
        ext x
        simp [Antitone]
      rw [hset]
      refine isClosed_iInter fun i => isClosed_iInter fun j => isClosed_iInter fun _ => ?_
      exact isClosed_le (continuous_apply j) (continuous_apply i)
    have hKeq : K = {x | Antitone x} ∩ Set.pi Set.univ (fun _ : Fin n => Set.Icc (-R) R) := by
      ext x
      simp [K, Pi.le_def, forall_and]
    rw [hKeq]
    exact hbox.inter_left hanti_closed
  have : CompactSpace K := isCompact_iff_compactSpace.mp hK_compact
  let Φ : K → (Fin n → ℂ) := fun x k => (∏ i : Fin n, (X - C (x.1 i : ℂ))).coeff k.1
  have hΦ_cont : Continuous Φ := by
    refine continuous_pi fun k => ?_
    exact (continuous_prod_X_sub_C_coeff Finset.univ k.1).comp continuous_subtype_val
  have hΦ_inj : Function.Injective Φ := by
    intro x y hxy
    exact Subtype.ext (antitone_eq_of_coeff_eq x.2.1 y.2.1 (congrFun hxy))
  have hΦ_ind := (hΦ_cont.isClosedEmbedding hΦ_inj).isInducing
  let g : U → K := fun t => ⟨r t.1, hr_anti t.1, hrK t.1 t.2⟩
  have hcomp_cont : Continuous (Φ ∘ g) := by
    refine continuous_pi fun k => ?_
    have heq : (fun t : U => (Φ (g t)) k) = fun t : U => (p t.1).coeff k.1 := by
      ext t
      dsimp [Φ, g]
      rw [← hr_prod t.1]
    change Continuous (fun t : U => (Φ (g t)) k)
    rw [heq]
    exact (hcoeff_cont k.1 k.2).comp continuous_subtype_val
  have hg_cont : Continuous g := hΦ_ind.continuous_iff.mpr hcomp_cont
  have hU_cont : ContinuousOn r U :=
    continuousOn_iff_continuous_domRestrict.mpr (continuous_subtype_val.comp hg_cont)
  exact hU_cont.continuousAt (hU_open.mem_nhds ht₀U)

end OMA.P_mo_453931

open Polynomial in
theorem OMA.solution : type_of% @OMA.S_mo_453931.main := by
  intro T _ n
  refine ⟨OMA.P_mo_453931.main_poly T n, ?_⟩
  intro a ha hherm
  refine OMA.P_mo_453931.main_poly T n (fun t => (a t).charpoly) ?_ ?_
  · intro w
    have heval : (fun t => ((a t).charpoly).eval w) = fun t => (Matrix.scalar (Fin n) w - a t).det := by
      ext t
      exact Matrix.eval_charpoly (a t) w
    rw [heval]
    exact Continuous.matrix_det (continuous_const.sub ha)
  · intro t
    exact ⟨(hherm t).eigenvalues, (hherm t).charpoly_eq⟩
