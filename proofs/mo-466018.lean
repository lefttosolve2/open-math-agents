import OMAStatements.S_mo_466018
import Mathlib

namespace MO466018Proof

open OMA.S_mo_466018 Filter Topology

universe u

/-! ## Section 1: Ultrametric Summability and Residue Field -/

section Ultrametric

private theorem summable_of_tendsto_cofinite_zero {E : Type*} [NormedAddCommGroup E]
    [IsUltrametricDist E] [CompleteSpace E] {ι : Type*} [DecidableEq ι]
    {f : ι → E} (hf : Tendsto (fun i => ‖f i‖) cofinite (nhds 0)) : Summable f := by
  have hcauchy : CauchySeq (fun s : Finset ι => ∑ i ∈ s, f i) := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    have hlt : ∀ᶠ i in cofinite, ‖f i‖ < ε / 2 :=
      hf.eventually (Iio_mem_nhds (half_pos hε))
    rw [Filter.eventually_cofinite] at hlt
    classical
    refine ⟨hlt.toFinset, fun s hs t ht => ?_⟩
    rw [dist_eq_norm]
    have hdiff : (∑ i ∈ s, f i) - (∑ i ∈ t, f i) =
        (∑ i ∈ s \ hlt.toFinset, f i) - (∑ i ∈ t \ hlt.toFinset, f i) := by
      have hs' : ∑ i ∈ s, f i = (∑ i ∈ hlt.toFinset, f i) + (∑ i ∈ s \ hlt.toFinset, f i) := by
        rw [← Finset.sum_union Finset.disjoint_sdiff, Finset.union_sdiff_of_subset hs]
      have ht' : ∑ i ∈ t, f i = (∑ i ∈ hlt.toFinset, f i) + (∑ i ∈ t \ hlt.toFinset, f i) := by
        rw [← Finset.sum_union Finset.disjoint_sdiff, Finset.union_sdiff_of_subset ht]
      rw [hs', ht']
      abel
    rw [hdiff]
    have h1 : ‖∑ i ∈ s \ hlt.toFinset, f i‖ ≤ ε / 2 := by
      refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (half_pos hε).le ?_
      intro i hi
      have hni : i ∉ hlt.toFinset := (Finset.mem_sdiff.mp hi).2
      have hni' : ‖f i‖ < ε / 2 := by simpa using hni
      exact hni'.le
    have h2 : ‖∑ i ∈ t \ hlt.toFinset, f i‖ ≤ ε / 2 := by
      refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (half_pos hε).le ?_
      intro i hi
      have hni : i ∉ hlt.toFinset := (Finset.mem_sdiff.mp hi).2
      have hni' : ‖f i‖ < ε / 2 := by simpa using hni
      exact hni'.le
    have hsub : ‖(∑ i ∈ s \ hlt.toFinset, f i) - (∑ i ∈ t \ hlt.toFinset, f i)‖ ≤ ε / 2 := by
      rw [sub_eq_add_neg]
      refine (IsUltrametricDist.norm_add_le_max _ _).trans ?_
      rw [norm_neg]
      exact max_le h1 h2
    exact hsub.trans_lt (half_lt_self hε)
  obtain ⟨L, hL⟩ := CompleteSpace.complete hcauchy
  exact ⟨L, hL⟩

private theorem norm_tsum_le_of_forall_le {E : Type*} [NormedAddCommGroup E]
    [IsUltrametricDist E] {ι : Type*} {f : ι → E} {C : ℝ}
    (hf : Summable f) (hC : 0 ≤ C) (hb : ∀ i, ‖f i‖ ≤ C) : ‖∑' i, f i‖ ≤ C := by
  have hhas : HasSum f (∑' i, f i) := hf.hasSum
  have hnorm : Tendsto (fun s : Finset ι => ‖∑ i ∈ s, f i‖) atTop (nhds ‖∑' i, f i‖) :=
    continuous_norm.continuousAt.tendsto.comp hhas
  exact le_of_tendsto' hnorm (fun s =>
    IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg hC (fun i _ => hb i))

private theorem tendsto_cofinite_of_norm_le {ι : Type*} {f : ι → ℝ} {g : ι → ℝ}
    (hf : ∀ i, 0 ≤ f i) (hfg : ∀ i, f i ≤ g i)
    (hg : Tendsto g cofinite (nhds 0)) : Tendsto f cofinite (nhds 0) :=
  squeeze_zero hf hfg hg

end Ultrametric

section FieldBasics

private theorem norm_natCast_le_one {K : Type u} [NormedField K] [IsUltrametricDist K] (n : ℕ) :
    ‖(n : K)‖ ≤ 1 := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Nat.cast_succ]
    exact (IsUltrametricDist.norm_add_le_max (S := K) (k : K) (1 : K)).trans
      (max_le ih norm_one.le)

private theorem norm_intCast_le_one {K : Type u} [NormedField K] [IsUltrametricDist K] (n : ℤ) :
    ‖(n : K)‖ ≤ 1 := by
  cases n with
  | ofNat k =>
    rw [Int.ofNat_eq_natCast, Int.cast_natCast]
    exact norm_natCast_le_one k
  | negSucc k =>
    rw [Int.cast_negSucc, norm_neg]
    exact norm_natCast_le_one (k + 1)

private theorem openDiskIdeal_isMaximal {K : Type u} [NormedField K] [IsUltrametricDist K] :
    (openDiskIdeal K).IsMaximal := by
  rw [Ideal.isMaximal_iff]
  refine ⟨?_, ?_⟩
  · intro h1
    have : ‖((1 : unitDiskSubring K) : K)‖ < 1 := h1
    simp at this
  · intro J x hIJ hxI hxJ
    have hx_not_lt : ¬ ‖(x : K)‖ < 1 := hxI
    have hx_eq : ‖(x : K)‖ = 1 := le_antisymm x.2 (not_lt.mp hx_not_lt)
    have hx_ne : (x : K) ≠ 0 := by
      intro h0
      rw [h0, norm_zero] at hx_eq
      exact zero_ne_one hx_eq
    have hinv_mem : (x : K)⁻¹ ∈ unitDiskSubring K := by
      show ‖(x : K)⁻¹‖ ≤ 1
      rw [norm_inv, hx_eq, inv_one]
    let y : unitDiskSubring K := ⟨(x : K)⁻¹, hinv_mem⟩
    have hyx : y * x = 1 := by
      apply Subtype.ext
      exact inv_mul_cancel₀ hx_ne
    rw [← hyx]
    exact J.mul_mem_left y hxJ

private noncomputable instance residueFieldField {K : Type u} [NormedField K]
    [IsUltrametricDist K] : Field (ResidueField K) :=
  let F₀ : Field (ResidueField K) :=
    @Ideal.Quotient.field _ _ (openDiskIdeal K) openDiskIdeal_isMaximal
  { toCommRing := residueFieldCommRing K
    inv := F₀.inv
    exists_pair_ne := F₀.exists_pair_ne
    mul_inv_cancel := F₀.mul_inv_cancel
    inv_zero := F₀.inv_zero
    nnqsmul := _
    qsmul := _ }

private theorem residueMk_eq_zero_iff {K : Type u} [NormedField K] [IsUltrametricDist K]
    (x : unitDiskSubring K) : residueMk K x = 0 ↔ ‖(x : K)‖ < 1 :=
  Ideal.Quotient.eq_zero_iff_mem

private theorem exists_norm_pos_lt_one {K : Type u} [NontriviallyNormedField K] :
    ∃ ϖ : K, 0 < ‖ϖ‖ ∧ ‖ϖ‖ < 1 := by
  obtain ⟨c, hc⟩ := NormedField.exists_one_lt_norm K
  have hc0 : 0 < ‖c‖ := zero_lt_one.trans hc
  refine ⟨c⁻¹, ?_, ?_⟩
  · rw [norm_inv]; exact inv_pos.mpr hc0
  · rw [norm_inv]; exact inv_lt_one_of_one_lt₀ hc

end FieldBasics

/-! ## Section 2: Ring Structure, Gauss Norm, Evaluation, and Identity Lemma -/

section TateRing

private theorem tate_ext {K : Type u} [NormedField K] {d : ℕ} {f g : TateAlgebraO K d}
    (h : ∀ I, f.coeff I = g.coeff I) : f = g := by
  cases f; cases g; congr; funext I; exact h I

private def toMvPowerSeries {K : Type u} [NormedField K] {d : ℕ} (f : TateAlgebraO K d) :
    MvPowerSeries (Fin d) K :=
  fun I => f.coeff I

private theorem coeff_toMvPowerSeries {K : Type u} [NormedField K] {d : ℕ}
    (f : TateAlgebraO K d) (I : Fin d →₀ ℕ) :
    MvPowerSeries.coeff I (toMvPowerSeries f) = f.coeff I := rfl

private theorem toMvPowerSeries_injective {K : Type u} [NormedField K] {d : ℕ} :
    Function.Injective (toMvPowerSeries (K := K) (d := d)) := by
  intro f g h
  exact tate_ext (fun I => congr_fun h I)

private theorem mem_antidiag_iff {d : ℕ} {I : Fin d →₀ ℕ} {p : (Fin d →₀ ℕ) × (Fin d →₀ ℕ)} :
    p ∈ Finset.HasAntidiagonal.antidiagonal I ↔ p.1 + p.2 = I :=
  Finset.HasAntidiagonal.mem_antidiagonal

private theorem norm_coeff_le_one_prod {K : Type u} [NormedField K] [IsUltrametricDist K] {d : ℕ}
    (f g : TateAlgebraO K d) (I : Fin d →₀ ℕ) :
    ‖∑ p ∈ Finset.HasAntidiagonal.antidiagonal I, f.coeff p.1 * g.coeff p.2‖ ≤ 1 := by
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one ?_
  intro p _
  rw [norm_mul]
  exact mul_le_one₀ (f.norm_le_one p.1) (norm_nonneg _) (g.norm_le_one p.2)

private theorem tendsto_zero_mul {K : Type u} [NormedField K] [IsUltrametricDist K] {d : ℕ}
    (f g : TateAlgebraO K d) :
    Tendsto (fun I : Fin d →₀ ℕ =>
      ‖∑ p ∈ Finset.HasAntidiagonal.antidiagonal I, f.coeff p.1 * g.coeff p.2‖)
      cofinite (nhds 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hf : ∀ᶠ J in cofinite, ‖f.coeff J‖ < ε := f.tendsto_zero.eventually (Iio_mem_nhds hε)
  have hg : ∀ᶠ L in cofinite, ‖g.coeff L‖ < ε := g.tendsto_zero.eventually (Iio_mem_nhds hε)
  rw [Filter.eventually_cofinite] at hf hg ⊢
  classical
  let Sf : Finset (Fin d →₀ ℕ) := hf.toFinset
  let Sg : Finset (Fin d →₀ ℕ) := hg.toFinset
  let S : Finset (Fin d →₀ ℕ) := (Sf ×ˢ Sg).image (fun p => p.1 + p.2)
  refine (S.finite_toSet).subset ?_
  intro I hI
  have hI' : ¬ ‖∑ p ∈ Finset.HasAntidiagonal.antidiagonal I, f.coeff p.1 * g.coeff p.2‖ < ε := by
    simpa [Real.dist_eq, abs_of_nonneg (norm_nonneg _)] using hI
  by_contra hInot
  apply hI'
  have hlt_all : ∀ p ∈ Finset.HasAntidiagonal.antidiagonal I, ‖f.coeff p.1 * g.coeff p.2‖ < ε := by
    intro p hp
    rw [mem_antidiag_iff] at hp
    by_cases h1 : p.1 ∈ Sf
    · have h2 : p.2 ∉ Sg := by
        intro h2
        apply hInot
        exact Finset.mem_image.mpr ⟨p, Finset.mem_product.mpr ⟨h1, h2⟩, hp⟩
      have h2lt : ‖g.coeff p.2‖ < ε := by simpa [Sg] using h2
      rw [norm_mul]
      exact (mul_le_of_le_one_left (norm_nonneg _) (f.norm_le_one p.1)).trans_lt h2lt
    · have h1lt : ‖f.coeff p.1‖ < ε := by simpa [Sf] using h1
      rw [norm_mul]
      exact (mul_le_of_le_one_right (norm_nonneg _) (g.norm_le_one p.2)).trans_lt h1lt
  by_cases hne : (Finset.HasAntidiagonal.antidiagonal I).Nonempty
  · obtain ⟨p₀, hp₀, hmax⟩ := Finset.exists_max_image _ (fun p => ‖f.coeff p.1 * g.coeff p.2‖) hne
    exact (IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (norm_nonneg _) hmax).trans_lt
      (hlt_all p₀ hp₀)
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.sum_empty, norm_zero]
    exact hε

private def tateZero {K : Type u} [NormedField K] (d : ℕ) : TateAlgebraO K d where
  coeff := 0
  norm_le_one _ := by simp
  tendsto_zero := by simp [tendsto_const_nhds]

private def tateOne {K : Type u} [NormedField K] (d : ℕ) : TateAlgebraO K d where
  coeff I := if I = 0 then 1 else 0
  norm_le_one I := by split_ifs <;> simp
  tendsto_zero := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    rw [Filter.eventually_cofinite]
    refine (Set.finite_singleton (0 : Fin d →₀ ℕ)).subset ?_
    intro I hI
    by_contra h0
    have h0' : I ≠ 0 := h0
    have hI' : ¬ (0 : ℝ) < ε := by simpa [h0'] using hI
    exact hI' hε

private def tateAdd {K : Type u} [NormedField K] [IsUltrametricDist K] {d : ℕ}
    (f g : TateAlgebraO K d) : TateAlgebraO K d where
  coeff I := f.coeff I + g.coeff I
  norm_le_one I := (IsUltrametricDist.norm_add_le_max _ _).trans
    (max_le (f.norm_le_one I) (g.norm_le_one I))
  tendsto_zero := tendsto_cofinite_of_norm_le (fun _ => norm_nonneg _)
    (fun I => IsUltrametricDist.norm_add_le_max _ _)
    (by simpa using f.tendsto_zero.max g.tendsto_zero)

private def tateNeg {K : Type u} [NormedField K] {d : ℕ}
    (f : TateAlgebraO K d) : TateAlgebraO K d where
  coeff I := -f.coeff I
  norm_le_one I := by rw [norm_neg]; exact f.norm_le_one I
  tendsto_zero := by simpa only [norm_neg] using f.tendsto_zero

private noncomputable def tateMul {K : Type u} [NormedField K] [IsUltrametricDist K] {d : ℕ}
    (f g : TateAlgebraO K d) : TateAlgebraO K d where
  coeff I := ∑ p ∈ Finset.HasAntidiagonal.antidiagonal I, f.coeff p.1 * g.coeff p.2
  norm_le_one := norm_coeff_le_one_prod f g
  tendsto_zero := tendsto_zero_mul f g

private def tateConst {K : Type u} [NormedField K] [IsUltrametricDist K] {d : ℕ}
    (c : unitDiskSubring K) : TateAlgebraO K d where
  coeff I := if I = 0 then (c : K) else 0
  norm_le_one I := by split_ifs; exact c.2; simp
  tendsto_zero := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    rw [Filter.eventually_cofinite]
    refine (Set.finite_singleton (0 : Fin d →₀ ℕ)).subset ?_
    intro I hI
    by_contra h0
    have h0' : I ≠ 0 := h0
    have hI' : ¬ (0 : ℝ) < ε := by simpa [h0'] using hI
    exact hI' hε

private noncomputable def tateX {K : Type u} [NormedField K] {d : ℕ} (i : Fin d) :
    TateAlgebraO K d where
  coeff I := if I = Finsupp.single i 1 then 1 else 0
  norm_le_one I := by split_ifs <;> simp
  tendsto_zero := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    rw [Filter.eventually_cofinite]
    refine (Set.finite_singleton (Finsupp.single i 1)).subset ?_
    intro I hI
    by_contra h0
    have h0' : I ≠ Finsupp.single i 1 := h0
    have hI' : ¬ (0 : ℝ) < ε := by simpa [h0'] using hI
    exact hI' hε

private theorem toMvPowerSeries_zero {K : Type u} [NormedField K] {d : ℕ} :
    toMvPowerSeries (tateZero (K := K) d) = 0 := rfl

private theorem toMvPowerSeries_one {K : Type u} [NormedField K] {d : ℕ} :
    toMvPowerSeries (tateOne (K := K) d) = 1 := by
  ext I
  rw [coeff_toMvPowerSeries, MvPowerSeries.coeff_one]
  rfl

private theorem toMvPowerSeries_add {K : Type u} [NormedField K] [IsUltrametricDist K] {d : ℕ}
    (f g : TateAlgebraO K d) :
    toMvPowerSeries (tateAdd f g) = toMvPowerSeries f + toMvPowerSeries g := by
  ext I
  rw [map_add, coeff_toMvPowerSeries, coeff_toMvPowerSeries, coeff_toMvPowerSeries]
  rfl

private theorem toMvPowerSeries_neg {K : Type u} [NormedField K] {d : ℕ}
    (f : TateAlgebraO K d) :
    toMvPowerSeries (tateNeg f) = -toMvPowerSeries f := by
  ext I
  rw [map_neg, coeff_toMvPowerSeries, coeff_toMvPowerSeries]
  rfl

private theorem toMvPowerSeries_mul {K : Type u} [NormedField K] [IsUltrametricDist K] {d : ℕ}
    (f g : TateAlgebraO K d) :
    toMvPowerSeries (tateMul f g) = toMvPowerSeries f * toMvPowerSeries g := by
  ext I
  rw [coeff_toMvPowerSeries, MvPowerSeries.coeff_mul]
  rfl

private theorem toMvPowerSeries_const_natCast {K : Type u} [NormedField K] [IsUltrametricDist K]
    {d : ℕ} (n : ℕ) :
    toMvPowerSeries (tateConst (K := K) (d := d) (n : unitDiskSubring K)) =
      (n : MvPowerSeries (Fin d) K) := by
  induction n with
  | zero =>
    ext I; rw [coeff_toMvPowerSeries, Nat.cast_zero]; simp [tateConst]
  | succ k ih =>
    have hadd : tateConst (K := K) (d := d) ((k + 1 : ℕ) : unitDiskSubring K) =
        tateAdd (tateConst (k : unitDiskSubring K)) (tateOne d) := by
      refine tate_ext fun I => ?_
      simp only [tateConst, tateAdd, tateOne, Nat.cast_succ, Subring.coe_add, Subring.coe_one]
      split_ifs <;> simp
    rw [hadd, toMvPowerSeries_add, ih, toMvPowerSeries_one, Nat.cast_succ]

private theorem toMvPowerSeries_const_intCast {K : Type u} [NormedField K] [IsUltrametricDist K]
    {d : ℕ} (n : ℤ) :
    toMvPowerSeries (tateConst (K := K) (d := d) (n : unitDiskSubring K)) =
      (n : MvPowerSeries (Fin d) K) := by
  cases n with
  | ofNat k => simpa using toMvPowerSeries_const_natCast (K := K) (d := d) k
  | negSucc k =>
    have hneg : tateConst (K := K) (d := d) ((Int.negSucc k : ℤ) : unitDiskSubring K) =
        tateNeg (tateConst ((k + 1 : ℕ) : unitDiskSubring K)) := by
      refine tate_ext fun I => ?_
      simp only [tateConst, tateNeg, Int.cast_negSucc, Subring.coe_neg, Subring.coe_natCast]
      split_ifs <;> simp
    rw [hneg, toMvPowerSeries_neg, toMvPowerSeries_const_natCast, Int.cast_negSucc]

private noncomputable instance tateCommRing {K : Type u} [NormedField K] [IsUltrametricDist K]
    (d : ℕ) : CommRing (TateAlgebraO K d) :=
  letI : Zero (TateAlgebraO K d) := ⟨tateZero d⟩
  letI : One (TateAlgebraO K d) := ⟨tateOne d⟩
  letI : Add (TateAlgebraO K d) := ⟨tateAdd⟩
  letI : Neg (TateAlgebraO K d) := ⟨tateNeg⟩
  letI : Mul (TateAlgebraO K d) := ⟨tateMul⟩
  letI : Sub (TateAlgebraO K d) := ⟨fun f g => tateAdd f (tateNeg g)⟩
  letI : SMul ℕ (TateAlgebraO K d) := ⟨nsmulRec⟩
  letI : SMul ℤ (TateAlgebraO K d) := ⟨zsmulRec⟩
  letI : Pow (TateAlgebraO K d) ℕ := ⟨fun f n => npowRec n f⟩
  letI : NatCast (TateAlgebraO K d) := ⟨fun n => tateConst (n : unitDiskSubring K)⟩
  letI : IntCast (TateAlgebraO K d) := ⟨fun n => tateConst (n : unitDiskSubring K)⟩
  Function.Injective.commRing toMvPowerSeries toMvPowerSeries_injective
    toMvPowerSeries_zero toMvPowerSeries_one toMvPowerSeries_add toMvPowerSeries_mul
    toMvPowerSeries_neg (fun f g => by
      change toMvPowerSeries (tateAdd f (tateNeg g)) = _
      rw [toMvPowerSeries_add, toMvPowerSeries_neg, sub_eq_add_neg])
    (fun n f => by
      induction n with
      | zero => exact (toMvPowerSeries_zero (K := K)).trans (zero_nsmul _).symm
      | succ k ih =>
        change toMvPowerSeries (tateAdd (nsmulRec k f) f) = _
        have ih' : toMvPowerSeries (nsmulRec k f) = k • toMvPowerSeries f := ih
        rw [toMvPowerSeries_add, ih', succ_nsmul])
    (fun n f => by
      cases n with
      | ofNat k =>
        change toMvPowerSeries (nsmulRec k f) = _
        induction k with
        | zero => exact (toMvPowerSeries_zero (K := K)).trans (zero_zsmul _).symm
        | succ m ih =>
          change toMvPowerSeries (tateAdd (nsmulRec m f) f) = _
          rw [toMvPowerSeries_add, ih]
          change (m : ℤ) • toMvPowerSeries f + toMvPowerSeries f =
            ((m + 1 : ℕ) : ℤ) • toMvPowerSeries f
          rw [Nat.cast_add, Nat.cast_one, add_zsmul, one_zsmul]
      | negSucc k =>
        change toMvPowerSeries (tateNeg (nsmulRec (k + 1) f)) = _
        rw [toMvPowerSeries_neg]
        have h : toMvPowerSeries (nsmulRec (k + 1) f) = (k + 1 : ℕ) • toMvPowerSeries f := by
          induction (k + 1) with
          | zero => exact (toMvPowerSeries_zero (K := K)).trans (zero_nsmul _).symm
          | succ m ih =>
            change toMvPowerSeries (tateAdd (nsmulRec m f) f) = _
            rw [toMvPowerSeries_add, ih, succ_nsmul]
        rw [h, negSucc_zsmul])
    (fun f n => by
      induction n with
      | zero => exact toMvPowerSeries_one
      | succ k ih =>
        change toMvPowerSeries (tateMul (npowRec k f) f) = _
        have ih' : toMvPowerSeries (npowRec k f) = toMvPowerSeries f ^ k := ih
        rw [toMvPowerSeries_mul, ih', pow_succ])
    toMvPowerSeries_const_natCast
    toMvPowerSeries_const_intCast

private theorem tate_coeff_zero {K : Type u} [NormedField K] [IsUltrametricDist K] {d : ℕ}
    (I : Fin d →₀ ℕ) : (0 : TateAlgebraO K d).coeff I = 0 := rfl

private theorem tate_coeff_one {K : Type u} [NormedField K] [IsUltrametricDist K] {d : ℕ}
    (I : Fin d →₀ ℕ) : (1 : TateAlgebraO K d).coeff I = if I = 0 then 1 else 0 := rfl

private theorem tate_coeff_add {K : Type u} [NormedField K] [IsUltrametricDist K] {d : ℕ}
    (f g : TateAlgebraO K d) (I : Fin d →₀ ℕ) :
    (f + g).coeff I = f.coeff I + g.coeff I := rfl

private theorem tate_coeff_sum {K : Type u} [NormedField K] [IsUltrametricDist K] {d : ℕ}
    {ι : Type*} (s : Finset ι) (f : ι → TateAlgebraO K d) (I : Fin d →₀ ℕ) :
    (∑ i ∈ s, f i).coeff I = ∑ i ∈ s, (f i).coeff I := by
  let evI : TateAlgebraO K d →+ K :=
    { toFun := fun a => a.coeff I
      map_zero' := tate_coeff_zero I
      map_add' := fun a b => tate_coeff_add a b I }
  exact map_sum evI f s

private theorem tate_coeff_neg {K : Type u} [NormedField K] [IsUltrametricDist K] {d : ℕ}
    (f : TateAlgebraO K d) (I : Fin d →₀ ℕ) : (-f).coeff I = -f.coeff I := rfl

private theorem tate_coeff_sub {K : Type u} [NormedField K] [IsUltrametricDist K] {d : ℕ}
    (f g : TateAlgebraO K d) (I : Fin d →₀ ℕ) :
    (f - g).coeff I = f.coeff I - g.coeff I := by
  change f.coeff I + -g.coeff I = f.coeff I - g.coeff I
  ring

private theorem tate_coeff_mul {K : Type u} [NormedField K] [IsUltrametricDist K] {d : ℕ}
    (f g : TateAlgebraO K d) (I : Fin d →₀ ℕ) :
    (f * g).coeff I = ∑ p ∈ Finset.HasAntidiagonal.antidiagonal I, f.coeff p.1 * g.coeff p.2 := rfl

private noncomputable def tateConstHom {K : Type u} [NormedField K] [IsUltrametricDist K] (d : ℕ) :
    unitDiskSubring K →+* TateAlgebraO K d where
  toFun := tateConst
  map_one' := tate_ext fun I => by simp [tateConst, tate_coeff_one]
  map_mul' a b := tate_ext fun I => by
    simp only [tateConst, tate_coeff_mul, Subring.coe_mul]
    by_cases hI : I = 0
    · subst hI
      rw [if_pos rfl, Finset.sum_eq_single ((0 : Fin d →₀ ℕ), (0 : Fin d →₀ ℕ))]
      · simp
      · intro p hp hne
        rw [mem_antidiag_iff] at hp
        have h1 : p.1 = 0 ∧ p.2 = 0 := add_eq_zero.mp hp
        exact absurd (Prod.ext h1.1 h1.2) hne
      · intro hnot; exfalso; apply hnot; rw [mem_antidiag_iff, add_zero]
    · rw [if_neg hI]
      symm
      refine Finset.sum_eq_zero fun p hp => ?_
      rw [mem_antidiag_iff] at hp
      by_cases h1 : p.1 = 0
      · have h2 : p.2 ≠ 0 := by intro h2; exact hI (by rw [← hp, h1, h2, add_zero])
        simp [h1, h2]
      · simp [h1]
  map_zero' := tate_ext fun I => by simp [tateConst, tate_coeff_zero]
  map_add' a b := tate_ext fun I => by
    simp only [tateConst, tate_coeff_add, Subring.coe_add]
    split_ifs <;> simp

private noncomputable instance tateAlgebra {K : Type u} [NormedField K] [IsUltrametricDist K]
    (d : ℕ) : Algebra (unitDiskSubring K) (TateAlgebraO K d) :=
  (tateConstHom d).toAlgebra

private theorem tate_coeff_smul {K : Type u} [NormedField K] [IsUltrametricDist K] {d : ℕ}
    (c : unitDiskSubring K) (f : TateAlgebraO K d) (I : Fin d →₀ ℕ) :
    (c • f).coeff I = (c : K) * f.coeff I := by
  rw [Algebra.smul_def, tate_coeff_mul]
  change ∑ p ∈ Finset.HasAntidiagonal.antidiagonal I,
    (if p.1 = 0 then (c : K) else 0) * f.coeff p.2 = (c : K) * f.coeff I
  rw [Finset.sum_eq_single (0, I)]
  · simp
  · intro p hp hne
    rw [mem_antidiag_iff] at hp
    have h1 : p.1 ≠ 0 := by
      intro h1
      apply hne
      exact Prod.ext h1 (by simpa [h1] using hp)
    simp [h1]
  · intro hmem
    exfalso; apply hmem
    rw [mem_antidiag_iff, zero_add]

private theorem exists_max_coeff {K : Type u} [NormedField K] [IsUltrametricDist K] {d : ℕ}
    {f : TateAlgebraO K d} (hf : f ≠ 0) :
    ∃ I₀ : Fin d →₀ ℕ, f.coeff I₀ ≠ 0 ∧ ∀ I, ‖f.coeff I‖ ≤ ‖f.coeff I₀‖ := by
  have hne : ∃ I₁, f.coeff I₁ ≠ 0 := by
    by_contra h
    push Not at h
    exact hf (tate_ext h)
  obtain ⟨I₁, hI₁⟩ := hne
  have hpos : 0 < ‖f.coeff I₁‖ := norm_pos_iff.mpr hI₁
  have hlt : ∀ᶠ I in cofinite, ‖f.coeff I‖ < ‖f.coeff I₁‖ :=
    f.tendsto_zero.eventually (Iio_mem_nhds hpos)
  rw [Filter.eventually_cofinite] at hlt
  classical
  let S : Finset (Fin d →₀ ℕ) := hlt.toFinset
  have hI₁S : I₁ ∈ S := by simp [S]
  obtain ⟨I₀, hI₀S, hmax⟩ := Finset.exists_max_image S (fun I => ‖f.coeff I‖) ⟨I₁, hI₁S⟩
  refine ⟨I₀, ?_, ?_⟩
  · have hge : ‖f.coeff I₁‖ ≤ ‖f.coeff I₀‖ := hmax I₁ hI₁S
    exact norm_pos_iff.mp (hpos.trans_le hge)
  · intro I
    by_cases hIS : I ∈ S
    · exact hmax I hIS
    · have hIlt : ‖f.coeff I‖ < ‖f.coeff I₁‖ := by simpa [S] using hIS
      exact hIlt.le.trans (hmax I₁ hI₁S)

private noncomputable def tateRedFun {K : Type u} [NormedField K] [IsUltrametricDist K] {d : ℕ}
    (f : TateAlgebraO K d) : MvPolynomial (Fin d) (ResidueField K) := by
  classical
  have hlt : ∀ᶠ I in cofinite, ‖f.coeff I‖ < 1 :=
    f.tendsto_zero.eventually (Iio_mem_nhds zero_lt_one)
  rw [Filter.eventually_cofinite] at hlt
  exact ∑ I ∈ hlt.toFinset, MvPolynomial.monomial I (residueMk K ⟨f.coeff I, f.norm_le_one I⟩)

private theorem coeff_tateRedFun {K : Type u} [NormedField K] [IsUltrametricDist K] {d : ℕ}
    (f : TateAlgebraO K d) (I : Fin d →₀ ℕ) :
    MvPolynomial.coeff I (tateRedFun f) = residueMk K ⟨f.coeff I, f.norm_le_one I⟩ := by
  classical
  unfold tateRedFun
  simp only [MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial]
  rw [Finset.sum_ite_eq']
  split_ifs with hmem
  · rfl
  · symm
    rw [residueMk_eq_zero_iff]
    simpa using hmem

/-- Reduction mod `m`: `O⟨T₁,…,T_d⟩ →+* k[T₁,…,T_d]`. -/
private noncomputable def tateRed {K : Type u} [NormedField K] [IsUltrametricDist K] {d : ℕ} :
    TateAlgebraO K d →+* MvPolynomial (Fin d) (ResidueField K) where
  toFun := tateRedFun
  map_one' := by
    ext I
    rw [coeff_tateRedFun, MvPolynomial.coeff_one]
    by_cases hI : I = 0
    · subst hI
      have h1 : (⟨(1 : TateAlgebraO K d).coeff 0, (1 : TateAlgebraO K d).norm_le_one 0⟩ :
          unitDiskSubring K) = 1 := Subtype.ext (by simp [tate_coeff_one])
      rw [h1, map_one, if_pos rfl]
    · have h0 : (⟨(1 : TateAlgebraO K d).coeff I, (1 : TateAlgebraO K d).norm_le_one I⟩ :
          unitDiskSubring K) = 0 := Subtype.ext (by simp [tate_coeff_one, hI])
      rw [h0, map_zero, if_neg (Ne.symm hI)]
  map_mul' f g := by
    ext I
    rw [MvPolynomial.coeff_mul, coeff_tateRedFun]
    simp_rw [coeff_tateRedFun]
    have hsum : (⟨(f * g).coeff I, (f * g).norm_le_one I⟩ : unitDiskSubring K) =
        ∑ p ∈ Finset.HasAntidiagonal.antidiagonal I,
          (⟨f.coeff p.1, f.norm_le_one p.1⟩ : unitDiskSubring K) *
            ⟨g.coeff p.2, g.norm_le_one p.2⟩ := by
      apply Subtype.ext
      rw [AddSubmonoidClass.coe_finsetSum]
      rfl
    rw [hsum, map_sum]
    refine Finset.sum_congr rfl fun p _ => map_mul (residueMk K) _ _
  map_zero' := by
    ext I
    rw [coeff_tateRedFun, MvPolynomial.coeff_zero]
    have h0 : (⟨(0 : TateAlgebraO K d).coeff I, (0 : TateAlgebraO K d).norm_le_one I⟩ :
        unitDiskSubring K) = 0 := Subtype.ext rfl
    rw [h0, map_zero]
  map_add' f g := by
    ext I
    rw [MvPolynomial.coeff_add, coeff_tateRedFun, coeff_tateRedFun, coeff_tateRedFun]
    have hadd : (⟨(f + g).coeff I, (f + g).norm_le_one I⟩ : unitDiskSubring K) =
        ⟨f.coeff I, f.norm_le_one I⟩ + ⟨g.coeff I, g.norm_le_one I⟩ := Subtype.ext rfl
    rw [hadd, map_add]

private theorem coeff_tateRed {K : Type u} [NormedField K] [IsUltrametricDist K] {d : ℕ}
    (f : TateAlgebraO K d) (I : Fin d →₀ ℕ) :
    MvPolynomial.coeff I (tateRed f) = residueMk K ⟨f.coeff I, f.norm_le_one I⟩ :=
  coeff_tateRedFun f I

private theorem tate_isDomain {K : Type u} [NormedField K] [IsUltrametricDist K] (d : ℕ) :
    IsDomain (TateAlgebraO K d) := by
  have hnt : Nontrivial (TateAlgebraO K d) := ⟨⟨0, 1, fun h => by
    have := congr_arg (fun f : TateAlgebraO K d => f.coeff 0) h
    simp [tate_coeff_zero, tate_coeff_one] at this⟩⟩
  have hnzd : NoZeroDivisors (TateAlgebraO K d) := by
    refine ⟨fun {f g} hfg => ?_⟩
    by_contra hne
    push Not at hne
    obtain ⟨hf, hg⟩ := hne
    obtain ⟨If, hIf_ne, hIf_max⟩ := exists_max_coeff hf
    obtain ⟨Ig, hIg_ne, hIg_max⟩ := exists_max_coeff hg
    let f1 : TateAlgebraO K d :=
      { coeff := fun I => (f.coeff If)⁻¹ * f.coeff I
        norm_le_one := fun I => by
          rw [norm_mul, norm_inv]
          exact (inv_mul_le_one₀ (norm_pos_iff.mpr hIf_ne)).mpr (hIf_max I)
        tendsto_zero := by
          have := f.tendsto_zero.const_mul ‖(f.coeff If)⁻¹‖
          simp only [mul_zero] at this
          simpa only [norm_mul] using this }
    let g1 : TateAlgebraO K d :=
      { coeff := fun I => (g.coeff Ig)⁻¹ * g.coeff I
        norm_le_one := fun I => by
          rw [norm_mul, norm_inv]
          exact (inv_mul_le_one₀ (norm_pos_iff.mpr hIg_ne)).mpr (hIg_max I)
        tendsto_zero := by
          have := g.tendsto_zero.const_mul ‖(g.coeff Ig)⁻¹‖
          simp only [mul_zero] at this
          simpa only [norm_mul] using this }
    have hf1_red : tateRed f1 ≠ 0 := by
      intro h0
      have hc := congr_arg (MvPolynomial.coeff If) h0
      rw [coeff_tateRed, MvPolynomial.coeff_zero, residueMk_eq_zero_iff] at hc
      change ‖(f.coeff If)⁻¹ * f.coeff If‖ < 1 at hc
      rw [inv_mul_cancel₀ hIf_ne, norm_one] at hc
      exact lt_irrefl 1 hc
    have hg1_red : tateRed g1 ≠ 0 := by
      intro h0
      have hc := congr_arg (MvPolynomial.coeff Ig) h0
      rw [coeff_tateRed, MvPolynomial.coeff_zero, residueMk_eq_zero_iff] at hc
      change ‖(g.coeff Ig)⁻¹ * g.coeff Ig‖ < 1 at hc
      rw [inv_mul_cancel₀ hIg_ne, norm_one] at hc
      exact lt_irrefl 1 hc
    have hprod0 : f1 * g1 = 0 := by
      refine tate_ext fun I => ?_
      rw [tate_coeff_mul, tate_coeff_zero]
      have hpull : ∑ p ∈ Finset.HasAntidiagonal.antidiagonal I, f1.coeff p.1 * g1.coeff p.2 =
          (f.coeff If)⁻¹ * (g.coeff Ig)⁻¹ * (f * g).coeff I := by
        rw [tate_coeff_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun p _ => by simp only [f1, g1]; ring
      rw [hpull, hfg, tate_coeff_zero, mul_zero]
    have hred0 : tateRed f1 * tateRed g1 = 0 := by
      rw [← map_mul, hprod0, map_zero]
    exact mul_ne_zero hf1_red hg1_red hred0
  exact @NoZeroDivisors.to_isDomain _ _ hnt hnzd

private theorem norm_monomial_le_one {K : Type u} [NormedField K] [IsUltrametricDist K] {d : ℕ}
    (x : Fin d → unitDiskSubring K) (I : Fin d →₀ ℕ) :
    ‖∏ i : Fin d, (x i : K) ^ (I i)‖ ≤ 1 := by
  rw [norm_prod]
  refine Finset.prod_le_one (fun i _ => norm_nonneg _) (fun i _ => ?_)
  rw [norm_pow]
  exact pow_le_one₀ (norm_nonneg _) (x i).2

private theorem tateEval_summable {K : Type u} [NormedField K] [IsUltrametricDist K]
    [CompleteSpace K] {d : ℕ} (f : TateAlgebraO K d) (x : Fin d → unitDiskSubring K) :
    Summable (fun I : Fin d →₀ ℕ => f.coeff I * ∏ i : Fin d, (x i : K) ^ (I i)) := by
  refine summable_of_tendsto_cofinite_zero ?_
  refine tendsto_cofinite_of_norm_le (fun _ => norm_nonneg _) (fun I => ?_) f.tendsto_zero
  rw [norm_mul]
  exact mul_le_of_le_one_right (norm_nonneg _) (norm_monomial_le_one x I)

private theorem norm_tateEval_le_one {K : Type u} [NormedField K] [IsUltrametricDist K]
    [CompleteSpace K] {d : ℕ} (f : TateAlgebraO K d) (x : Fin d → unitDiskSubring K) :
    ‖tateEval f (fun i => (x i : K))‖ ≤ 1 := by
  refine norm_tsum_le_of_forall_le (tateEval_summable f x) zero_le_one (fun I => ?_)
  rw [norm_mul]
  exact mul_le_one₀ (f.norm_le_one I) (norm_nonneg _) (norm_monomial_le_one x I)

private theorem tateEval_zero {K : Type u} [NormedField K] [IsUltrametricDist K] {d : ℕ}
    (x : Fin d → K) : tateEval (0 : TateAlgebraO K d) x = 0 := by
  simp [tateEval, tate_coeff_zero]

private theorem tateEval_one {K : Type u} [NormedField K] [IsUltrametricDist K] {d : ℕ}
    (x : Fin d → K) : tateEval (1 : TateAlgebraO K d) x = 1 := by
  unfold tateEval
  rw [tsum_eq_single (0 : Fin d →₀ ℕ)]
  · simp [tate_coeff_one]
  · intro I hI; simp [tate_coeff_one, hI]

private theorem tateEval_const {K : Type u} [NormedField K] [IsUltrametricDist K] {d : ℕ}
    (c : unitDiskSubring K) (x : Fin d → K) : tateEval (tateConst c) x = (c : K) := by
  unfold tateEval
  rw [tsum_eq_single (0 : Fin d →₀ ℕ)]
  · simp [tateConst]
  · intro I hI; simp [tateConst, hI]

private theorem tateEval_X {K : Type u} [NormedField K] {d : ℕ} (i : Fin d) (x : Fin d → K) :
    tateEval (tateX i) x = x i := by
  unfold tateEval
  rw [tsum_eq_single (Finsupp.single i 1)]
  · simp [tateX, Finsupp.single_apply]
  · intro I hI; simp [tateX, hI]

private theorem tateEval_add {K : Type u} [NormedField K] [IsUltrametricDist K] [CompleteSpace K]
    {d : ℕ} (f g : TateAlgebraO K d) (x : Fin d → unitDiskSubring K) :
    tateEval (f + g) (fun i => (x i : K)) =
      tateEval f (fun i => (x i : K)) + tateEval g (fun i => (x i : K)) := by
  unfold tateEval
  simp_rw [tate_coeff_add, add_mul]
  exact (tateEval_summable f x).tsum_add (tateEval_summable g x)

private theorem tateEval_sub_finset_norm_le {K : Type u} [NormedField K] [IsUltrametricDist K]
    [CompleteSpace K] {d : ℕ} (f : TateAlgebraO K d) (x : Fin d → unitDiskSubring K)
    (Sf : Finset (Fin d →₀ ℕ)) {ε : ℝ} (hε : 0 ≤ ε)
    (hSf : ∀ J ∉ Sf, ‖f.coeff J‖ ≤ ε) :
    ‖tateEval f (fun i => (x i : K)) -
      ∑ J ∈ Sf, f.coeff J * ∏ i : Fin d, (x i : K) ^ (J i)‖ ≤ ε := by
  let term : (Fin d →₀ ℕ) → K := fun J => f.coeff J * ∏ i : Fin d, (x i : K) ^ (J i)
  have h1 : Summable (fun J => if J ∈ Sf then term J else 0) :=
    summable_of_ne_finset_zero (s := Sf) (fun J hJ => if_neg hJ)
  have hsub : Summable (fun J => term J - if J ∈ Sf then term J else 0) :=
    (tateEval_summable f x).sub h1
  have heq : tateEval f (fun i => (x i : K)) - ∑ J ∈ Sf, term J =
      ∑' J, (term J - if J ∈ Sf then term J else 0) := by
    rw [(tateEval_summable f x).tsum_sub h1]
    congr 1
    rw [tsum_eq_sum (s := Sf) (fun J hJ => if_neg hJ)]
    exact (Finset.sum_congr rfl fun J hJ => if_pos hJ).symm
  rw [heq]
  refine norm_tsum_le_of_forall_le hsub hε fun J => ?_
  by_cases hJ : J ∈ Sf
  · simp [hJ, hε]
  · rw [if_neg hJ, sub_zero, norm_mul]
    exact (mul_le_of_le_one_right (norm_nonneg _) (norm_monomial_le_one x J)).trans (hSf J hJ)

private theorem tateEval_mul {K : Type u} [NormedField K] [IsUltrametricDist K] [CompleteSpace K]
    {d : ℕ} (f g : TateAlgebraO K d) (x : Fin d → unitDiskSubring K) :
    tateEval (f * g) (fun i => (x i : K)) =
      tateEval f (fun i => (x i : K)) * tateEval g (fun i => (x i : K)) := by
  apply eq_of_forall_dist_le
  intro ε hε
  rw [dist_eq_norm]
  have hf : ∀ᶠ J in cofinite, ‖f.coeff J‖ < ε := f.tendsto_zero.eventually (Iio_mem_nhds hε)
  have hg : ∀ᶠ L in cofinite, ‖g.coeff L‖ < ε := g.tendsto_zero.eventually (Iio_mem_nhds hε)
  rw [Filter.eventually_cofinite] at hf hg
  classical
  let Sf : Finset (Fin d →₀ ℕ) := hf.toFinset
  let Sg : Finset (Fin d →₀ ℕ) := hg.toFinset
  let S : Finset (Fin d →₀ ℕ) := (Sf ×ˢ Sg).image (fun p => p.1 + p.2)
  let mon : (Fin d →₀ ℕ) → K := fun I => ∏ i : Fin d, (x i : K) ^ (I i)
  have hmon_mul : ∀ J L, mon (J + L) = mon J * mon L := by
    intro J L
    simp only [mon, Finsupp.coe_add, Pi.add_apply, pow_add, Finset.prod_mul_distrib]
  have hmon_le : ∀ I, ‖mon I‖ ≤ 1 := norm_monomial_le_one x
  let pf : K := ∑ J ∈ Sf, f.coeff J * mon J
  let pg : K := ∑ L ∈ Sg, g.coeff L * mon L
  have hpf_le : ‖pf‖ ≤ 1 :=
    IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one fun J _ =>
      (norm_mul _ _).le.trans (mul_le_one₀ (f.norm_le_one J) (norm_nonneg _) (hmon_le J))
  have hpg_le : ‖pg‖ ≤ 1 :=
    IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one fun L _ =>
      (norm_mul _ _).le.trans (mul_le_one₀ (g.norm_le_one L) (norm_nonneg _) (hmon_le L))
  have hrf : ‖tateEval f (fun i => (x i : K)) - pf‖ ≤ ε :=
    tateEval_sub_finset_norm_le f x Sf hε.le fun J hJ =>
      (by simpa [Sf] using hJ : ‖f.coeff J‖ < ε).le
  have hrg : ‖tateEval g (fun i => (x i : K)) - pg‖ ≤ ε :=
    tateEval_sub_finset_norm_le g x Sg hε.le fun L hL =>
      (by simpa [Sg] using hL : ‖g.coeff L‖ < ε).le
  have hprod_eq : pf * pg =
      ∑ I ∈ S, (∑ p ∈ (Finset.HasAntidiagonal.antidiagonal I).filter (fun p => p.1 ∈ Sf ∧ p.2 ∈ Sg),
        f.coeff p.1 * g.coeff p.2) * mon I := by
    dsimp only [pf, pg]
    rw [Finset.sum_mul_sum, ← Finset.sum_product']
    have hrew : ∀ p : (Fin d →₀ ℕ) × (Fin d →₀ ℕ),
        f.coeff p.1 * mon p.1 * (g.coeff p.2 * mon p.2) =
        (f.coeff p.1 * g.coeff p.2) * mon (p.1 + p.2) := by
      intro p; rw [hmon_mul]; ring
    rw [Finset.sum_congr rfl fun p _ => hrew p]
    rw [← Finset.sum_fiberwise_of_maps_to (g := fun p => p.1 + p.2) (t := S)
      (fun p hp => Finset.mem_image.mpr ⟨p, hp, rfl⟩)]
    refine Finset.sum_congr rfl fun I _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr ?_ (fun p hp => by
      rw [Finset.mem_filter] at hp
      rw [mem_antidiag_iff.mp hp.1])
    ext p
    simp only [Finset.mem_filter, Finset.mem_product, mem_antidiag_iff]
    tauto
  have hfg_diff : ‖tateEval (f * g) (fun i => (x i : K)) - pf * pg‖ ≤ ε := by
    let g_fin : (Fin d →₀ ℕ) → K := fun I =>
      if I ∈ S then (∑ p ∈ (Finset.HasAntidiagonal.antidiagonal I).filter
        (fun p => p.1 ∈ Sf ∧ p.2 ∈ Sg), f.coeff p.1 * g.coeff p.2) * mon I else 0
    have h1 : Summable g_fin := summable_of_ne_finset_zero (s := S) (fun I hI => if_neg hI)
    have hsub_sum : Summable (fun I => (f * g).coeff I * mon I - g_fin I) :=
      (tateEval_summable (f * g) x).sub h1
    have htsum_eq : tateEval (f * g) (fun i => (x i : K)) - pf * pg =
        ∑' I, ((f * g).coeff I * mon I - g_fin I) := by
      rw [(tateEval_summable (f * g) x).tsum_sub h1]
      congr 1
      rw [hprod_eq, tsum_eq_sum (s := S) (fun I hI => if_neg hI)]
      exact (Finset.sum_congr rfl fun I hI => if_pos hI).symm
    rw [htsum_eq]
    refine norm_tsum_le_of_forall_le hsub_sum hε.le fun I => ?_
    have hcoeff_sub : (f * g).coeff I * mon I - g_fin I =
        (∑ p ∈ (Finset.HasAntidiagonal.antidiagonal I).filter
          (fun p => ¬ (p.1 ∈ Sf ∧ p.2 ∈ Sg)), f.coeff p.1 * g.coeff p.2) * mon I := by
      dsimp only [g_fin]
      split_ifs with hIS
      · rw [← sub_mul, tate_coeff_mul]
        congr 1
        have hpart := Finset.sum_filter_add_sum_filter_not (Finset.HasAntidiagonal.antidiagonal I)
          (fun p => p.1 ∈ Sf ∧ p.2 ∈ Sg) (fun p => f.coeff p.1 * g.coeff p.2)
        exact sub_eq_of_eq_add' hpart.symm
      · rw [sub_zero, tate_coeff_mul]
        congr 1
        symm
        refine Finset.sum_filter_of_ne fun p hp _ => ?_
        intro hboth
        apply hIS
        rw [mem_antidiag_iff] at hp
        exact Finset.mem_image.mpr ⟨p, Finset.mem_product.mpr hboth, hp⟩
    rw [hcoeff_sub, norm_mul]
    refine (mul_le_of_le_one_right (norm_nonneg _) (hmon_le I)).trans ?_
    refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg hε.le fun p hp => ?_
    rw [Finset.mem_filter, not_and_or] at hp
    rcases hp.2 with h1 | h2
    · have h1lt : ‖f.coeff p.1‖ < ε := by simpa [Sf] using h1
      rw [norm_mul]
      exact ((mul_le_of_le_one_right (norm_nonneg _) (g.norm_le_one p.2)).trans_lt h1lt).le
    · have h2lt : ‖g.coeff p.2‖ < ε := by simpa [Sg] using h2
      rw [norm_mul]
      exact ((mul_le_of_le_one_left (norm_nonneg _) (f.norm_le_one p.1)).trans_lt h2lt).le
  have hcomb : tateEval (f * g) (fun i => (x i : K)) -
      tateEval f (fun i => (x i : K)) * tateEval g (fun i => (x i : K)) =
      (tateEval (f * g) (fun i => (x i : K)) - pf * pg) +
      ((pf - tateEval f (fun i => (x i : K))) * pg +
        tateEval f (fun i => (x i : K)) * (pg - tateEval g (fun i => (x i : K)))) := by ring
  rw [hcomb]
  refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le hfg_diff ?_)
  refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_)
  · rw [norm_mul, norm_sub_rev]
    exact (mul_le_of_le_one_right (norm_nonneg _) hpg_le).trans hrf
  · rw [norm_mul, norm_sub_rev]
    exact (mul_le_of_le_one_left (norm_nonneg _) (norm_tateEval_le_one f x)).trans hrg

private noncomputable def tateEvalAlgHom {K : Type u} [NormedField K] [IsUltrametricDist K]
    [CompleteSpace K] {d : ℕ} (x : Fin d → unitDiskSubring K) :
    TateAlgebraO K d →ₐ[unitDiskSubring K] unitDiskSubring K where
  toFun f := ⟨tateEval f (fun i => (x i : K)), norm_tateEval_le_one f x⟩
  map_one' := Subtype.ext (tateEval_one _)
  map_mul' f g := Subtype.ext (tateEval_mul f g x)
  map_zero' := Subtype.ext (tateEval_zero _)
  map_add' f g := Subtype.ext (tateEval_add f g x)
  commutes' c := Subtype.ext (tateEval_const c _)

/-- 1D Identity Lemma: a convergent power series on `O` vanishing everywhere is zero. -/
private theorem eq_zero_of_eval_zero_one {K : Type u} [NontriviallyNormedField K]
    [IsUltrametricDist K] [CompleteSpace K]
    (c : ℕ → K) (hc : Tendsto (fun m => ‖c m‖) cofinite (nhds 0))
    (hzero : ∀ x : unitDiskSubring K, (∑' m : ℕ, c m * (x : K) ^ m) = 0) :
    ∀ m, c m = 0 := by
  by_contra hne
  push Not at hne
  classical
  let m₀ := Nat.find hne
  have hm₀ : c m₀ ≠ 0 := Nat.find_spec hne
  have hlt : ∀ m < m₀, c m = 0 := fun m hm => not_not.mp (Nat.find_min hne hm)
  obtain ⟨ϖ, hϖ_pos, hϖ_lt⟩ := exists_norm_pos_lt_one (K := K)
  have hbdd : ∃ C : ℝ, 0 < C ∧ ∀ m, ‖c m‖ ≤ C := by
    have h1 : ∀ᶠ m in cofinite, ‖c m‖ < 1 := hc.eventually (Iio_mem_nhds zero_lt_one)
    rw [Filter.eventually_cofinite] at h1
    let S := h1.toFinset
    by_cases hS : S.Nonempty
    · obtain ⟨m₁, _, hmax⟩ := Finset.exists_max_image S (fun m => ‖c m‖) hS
      refine ⟨max 1 ‖c m₁‖, lt_max_of_lt_left zero_lt_one, fun m => ?_⟩
      by_cases hmS : m ∈ S
      · exact (hmax m hmS).trans (le_max_right _ _)
      · have : ‖c m‖ < 1 := by simpa [S] using hmS
        exact this.le.trans (le_max_left _ _)
    · refine ⟨1, zero_lt_one, fun m => ?_⟩
      have hmS : m ∉ S := by
        rw [Finset.not_nonempty_iff_eq_empty.mp hS]; exact Finset.notMem_empty m
      have : ‖c m‖ < 1 := by simpa [S] using hmS
      exact this.le
  obtain ⟨C, hC_pos, hC⟩ := hbdd
  have htend : Tendsto (fun N : ℕ => ‖ϖ‖ ^ N) atTop (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one hϖ_pos.le hϖ_lt
  have hsmall : ∀ᶠ N in atTop, ‖ϖ‖ ^ N < ‖c m₀‖ / C :=
    htend.eventually (Iio_mem_nhds (div_pos (norm_pos_iff.mpr hm₀) hC_pos))
  obtain ⟨N, hN⟩ := hsmall.exists
  have hN' : C * ‖ϖ‖ ^ N < ‖c m₀‖ := by
    rwa [mul_comm, ← lt_div_iff₀ hC_pos]
  let x : unitDiskSubring K := ⟨ϖ ^ N, show ‖ϖ ^ N‖ ≤ 1 by
    rw [norm_pow]; exact pow_le_one₀ hϖ_pos.le hϖ_lt.le⟩
  have hx_ne : (x : K) ≠ 0 := pow_ne_zero N (norm_pos_iff.mp hϖ_pos)
  have hsum : Summable (fun m : ℕ => c m * (x : K) ^ m) := by
    refine summable_of_tendsto_cofinite_zero ?_
    refine tendsto_cofinite_of_norm_le (fun _ => norm_nonneg _) (fun m => ?_) hc
    rw [norm_mul, norm_pow]
    exact mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) x.2)
  have h0 := hzero x
  have htail_sum : Summable (fun k : ℕ => c (m₀ + 1 + k) * (x : K) ^ (k + 1)) := by
    refine summable_of_tendsto_cofinite_zero ?_
    have hinj : Function.Injective (fun k : ℕ => m₀ + 1 + k) := fun a b h => by
      dsimp only at h; omega
    have hshift : Tendsto (fun k : ℕ => ‖c (m₀ + 1 + k)‖) cofinite (nhds 0) :=
      hc.comp hinj.tendsto_cofinite
    refine tendsto_cofinite_of_norm_le (fun _ => norm_nonneg _) (fun k => ?_) hshift
    rw [norm_mul, norm_pow]
    exact mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) x.2)
  have hfactor : (∑' m : ℕ, c m * (x : K) ^ m) =
      (x : K) ^ m₀ * (c m₀ + ∑' k : ℕ, c (m₀ + 1 + k) * (x : K) ^ (k + 1)) := by
    have hdrop : (∑' m : ℕ, c m * (x : K) ^ m) = ∑' k : ℕ, c (m₀ + k) * (x : K) ^ (m₀ + k) := by
      have h1 := hsum.sum_add_tsum_nat_add m₀
      have h0s : ∑ i ∈ Finset.range m₀, c i * (x : K) ^ i = 0 :=
        Finset.sum_eq_zero fun i hi => by rw [hlt i (Finset.mem_range.mp hi), zero_mul]
      rw [h0s, zero_add] at h1
      simpa [add_comm] using h1.symm
    rw [hdrop]
    have hsum2 : Summable (fun k : ℕ => c (m₀ + k) * (x : K) ^ (m₀ + k)) :=
      hsum.comp_injective (fun a b h => by omega)
    have hstep := hsum2.sum_add_tsum_nat_add 1
    rw [Finset.sum_range_one] at hstep
    rw [← hstep, mul_add, ← htail_sum.tsum_mul_left]
    congr 1
    · simp [mul_comm]
    · congr 1; funext k
      have : m₀ + (k + 1) = m₀ + 1 + k := by omega
      rw [this, pow_add]; ring
  rw [hfactor] at h0
  have hinner : c m₀ + ∑' k : ℕ, c (m₀ + 1 + k) * (x : K) ^ (k + 1) = 0 :=
    (mul_eq_zero.mp h0).resolve_left (pow_ne_zero m₀ hx_ne)
  have hnorm_tail : ‖∑' k : ℕ, c (m₀ + 1 + k) * (x : K) ^ (k + 1)‖ ≤ C * ‖ϖ‖ ^ N := by
    refine norm_tsum_le_of_forall_le htail_sum (mul_nonneg hC_pos.le (pow_nonneg hϖ_pos.le N))
      fun k => ?_
    rw [norm_mul, norm_pow]
    have hx_norm : ‖(x : K)‖ = ‖ϖ‖ ^ N := norm_pow ϖ N
    rw [hx_norm]
    have hpow : (‖ϖ‖ ^ N) ^ (k + 1) ≤ ‖ϖ‖ ^ N := by
      rw [pow_succ']
      exact mul_le_of_le_one_right (pow_nonneg hϖ_pos.le N)
        (pow_le_one₀ (pow_nonneg hϖ_pos.le N) (pow_le_one₀ hϖ_pos.le hϖ_lt.le))
    exact mul_le_mul (hC _) hpow (pow_nonneg (pow_nonneg hϖ_pos.le N) _) hC_pos.le
  have heq : ‖c m₀‖ = ‖∑' k : ℕ, c (m₀ + 1 + k) * (x : K) ^ (k + 1)‖ := by
    have : c m₀ = -(∑' k : ℕ, c (m₀ + 1 + k) * (x : K) ^ (k + 1)) :=
      eq_neg_of_add_eq_zero_left hinner
    rw [this, norm_neg]
  linarith

private noncomputable def initFinsupp {d : ℕ} (I : Fin (d + 1) →₀ ℕ) : Fin d →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm (fun i => I i.castSucc)

private noncomputable def snocFinsupp {d : ℕ} (J : Fin d →₀ ℕ) (k : ℕ) : Fin (d + 1) →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm (Fin.snoc (fun i => J i) k)

private theorem snocFinsupp_init_last {d : ℕ} (I : Fin (d + 1) →₀ ℕ) :
    snocFinsupp (initFinsupp I) (I (Fin.last d)) = I := by
  ext j
  refine Fin.lastCases ?_ ?_ j
  · simp [snocFinsupp, initFinsupp]
  · intro i; simp [snocFinsupp, initFinsupp]

private theorem initFinsupp_snoc {d : ℕ} (J : Fin d →₀ ℕ) (k : ℕ) :
    initFinsupp (snocFinsupp J k) = J := by
  ext i; simp [initFinsupp, snocFinsupp]

private theorem snocFinsupp_last {d : ℕ} (J : Fin d →₀ ℕ) (k : ℕ) :
    snocFinsupp J k (Fin.last d) = k := by
  simp [snocFinsupp]

private noncomputable def sliceLast {K : Type u} [NormedField K] {d : ℕ}
    (f : TateAlgebraO K (d + 1)) (k : ℕ) : TateAlgebraO K d where
  coeff J := f.coeff (snocFinsupp J k)
  norm_le_one J := f.norm_le_one _
  tendsto_zero := f.tendsto_zero.comp
    (Function.Injective.tendsto_cofinite fun J₁ J₂ h => by
      have := congr_arg initFinsupp h
      rwa [initFinsupp_snoc, initFinsupp_snoc] at this)

private theorem tateEval_snoc {K : Type u} [NormedField K] [IsUltrametricDist K]
    [CompleteSpace K] {d : ℕ} (f : TateAlgebraO K (d + 1))
    (x : Fin d → unitDiskSubring K) (t : unitDiskSubring K) :
    let xt : Fin (d + 1) → unitDiskSubring K := Fin.snoc x t
    tateEval f (fun j => (xt j : K)) =
      ∑' k : ℕ, tateEval (sliceLast f k) (fun i => (x i : K)) * (t : K) ^ k := by
  intro xt
  let e' : ℕ × (Fin d →₀ ℕ) ≃ (Fin (d + 1) →₀ ℕ) :=
    { toFun := fun p => snocFinsupp p.2 p.1
      invFun := fun I => (I (Fin.last d), initFinsupp I)
      left_inv := fun p => Prod.ext (snocFinsupp_last p.2 p.1) (initFinsupp_snoc p.2 p.1)
      right_inv := snocFinsupp_init_last }
  have hprod_term : ∀ (k : ℕ) (J : Fin d →₀ ℕ),
      ∏ j : Fin (d + 1), (xt j : K) ^ (snocFinsupp J k j) =
        (∏ i : Fin d, (x i : K) ^ (J i)) * (t : K) ^ k := by
    intro k J
    rw [Fin.prod_univ_castSucc]
    simp [xt, snocFinsupp]
  have hsum_swap : Summable (fun p : ℕ × (Fin d →₀ ℕ) =>
      f.coeff (snocFinsupp p.2 p.1) *
        ((∏ i : Fin d, (x i : K) ^ (p.2 i)) * (t : K) ^ p.1)) := by
    have h := (tateEval_summable f xt).comp_injective e'.injective
    refine h.congr fun p => ?_
    change f.coeff (snocFinsupp p.2 p.1) * ∏ j, (xt j : K) ^ (snocFinsupp p.2 p.1 j) = _
    rw [hprod_term p.1 p.2]
  have hsum_k : ∀ k : ℕ, Summable (fun J : Fin d →₀ ℕ =>
      f.coeff (snocFinsupp J k) * ((∏ i : Fin d, (x i : K) ^ (J i)) * (t : K) ^ k)) := by
    intro k
    have := (tateEval_summable (sliceLast f k) x).mul_right ((t : K) ^ k)
    refine this.congr fun J => ?_
    change (sliceLast f k).coeff J * (∏ i, (x i : K) ^ (J i)) * (t : K) ^ k = _
    rw [mul_assoc]; rfl
  unfold tateEval
  rw [← e'.tsum_eq]
  have hrew : (∑' p : ℕ × (Fin d →₀ ℕ),
      f.coeff (e' p) * ∏ j : Fin (d + 1), (xt j : K) ^ (e' p j)) =
      ∑' p : ℕ × (Fin d →₀ ℕ),
        f.coeff (snocFinsupp p.2 p.1) *
          ((∏ i : Fin d, (x i : K) ^ (p.2 i)) * (t : K) ^ p.1) := by
    refine tsum_congr fun p => ?_
    change f.coeff (snocFinsupp p.2 p.1) * ∏ j, (xt j : K) ^ (snocFinsupp p.2 p.1 j) = _
    rw [hprod_term p.1 p.2]
  rw [hrew, hsum_swap.tsum_prod' hsum_k]
  refine tsum_congr fun k => ?_
  rw [← (tateEval_summable (sliceLast f k) x).tsum_mul_right]
  refine tsum_congr fun J => ?_
  change f.coeff (snocFinsupp J k) * ((∏ i, (x i : K) ^ (J i)) * (t : K) ^ k) =
    f.coeff (snocFinsupp J k) * (∏ i, (x i : K) ^ (J i)) * (t : K) ^ k
  rw [mul_assoc]

/-- Multivariable Identity Lemma: every nonzero `f ∈ O⟨T₁,…,T_d⟩` is nonzero at some `x ∈ O^d`. -/
private theorem exists_eval_ne_zero {K : Type u} [NontriviallyNormedField K]
    [IsUltrametricDist K] [CompleteSpace K] :
    ∀ {d : ℕ} (f : TateAlgebraO K d), f ≠ 0 →
      ∃ x : Fin d → unitDiskSubring K, tateEval f (fun i => (x i : K)) ≠ 0
  | 0, f, hf => by
    refine ⟨Fin.elim0, ?_⟩
    have h0 : f.coeff 0 ≠ 0 := by
      intro h0
      apply hf
      refine tate_ext fun I => ?_
      have : I = 0 := Subsingleton.elim I 0
      rw [this, h0, tate_coeff_zero]
    unfold tateEval
    rw [tsum_eq_single (0 : Fin 0 →₀ ℕ)]
    · simpa using h0
    · intro I hI; exact absurd (Subsingleton.elim I 0) hI
  | d + 1, f, hf => by
    have hex : ∃ k : ℕ, sliceLast f k ≠ 0 := by
      by_contra h
      push Not at h
      apply hf
      refine tate_ext fun I => ?_
      have hk := congr_arg (fun g : TateAlgebraO K d => g.coeff (initFinsupp I))
        (h (I (Fin.last d)))
      change f.coeff (snocFinsupp (initFinsupp I) (I (Fin.last d))) = 0 at hk
      rwa [snocFinsupp_init_last] at hk
    obtain ⟨k₀, hk₀⟩ := hex
    obtain ⟨x', hx'⟩ := exists_eval_ne_zero (sliceLast f k₀) hk₀
    by_contra hall
    push Not at hall
    have hslice_tend : Tendsto (fun k : ℕ => ‖tateEval (sliceLast f k) (fun i => (x' i : K))‖)
        cofinite (nhds 0) := by
      rw [Metric.tendsto_nhds]
      intro ε hε
      have hlt : ∀ᶠ I in cofinite, ‖f.coeff I‖ < ε := f.tendsto_zero.eventually (Iio_mem_nhds hε)
      rw [Filter.eventually_cofinite] at hlt
      classical
      let S : Finset ℕ := hlt.toFinset.image (fun I => I (Fin.last d))
      rw [Filter.eventually_cofinite]
      refine S.finite_toSet.subset ?_
      intro k hk
      have hk' : ¬ ‖tateEval (sliceLast f k) (fun i => (x' i : K))‖ < ε := by
        simpa [Real.dist_eq, abs_of_nonneg (norm_nonneg _)] using hk
      by_contra hkS
      apply hk'
      have hlt_all : ∀ J : Fin d →₀ ℕ, ‖(sliceLast f k).coeff J‖ < ε := by
        intro J
        have hnot : snocFinsupp J k ∉ hlt.toFinset := by
          intro hmem
          apply hkS
          exact Finset.mem_image.mpr ⟨snocFinsupp J k, hmem, snocFinsupp_last J k⟩
        simpa [sliceLast] using hnot
      have hbound : ∃ δ, δ < ε ∧ 0 ≤ δ ∧ ∀ J, ‖(sliceLast f k).coeff J‖ ≤ δ := by
        have h2 : ∀ᶠ J in cofinite, ‖(sliceLast f k).coeff J‖ < ε / 2 :=
          (sliceLast f k).tendsto_zero.eventually (Iio_mem_nhds (half_pos hε))
        rw [Filter.eventually_cofinite] at h2
        let S2 := h2.toFinset
        by_cases hS2 : S2.Nonempty
        · obtain ⟨J₁, _, hmax⟩ := Finset.exists_max_image S2
            (fun J => ‖(sliceLast f k).coeff J‖) hS2
          refine ⟨max (ε / 2) ‖(sliceLast f k).coeff J₁‖,
            max_lt (half_lt_self hε) (hlt_all J₁),
            le_max_of_le_left (half_pos hε).le, fun J => ?_⟩
          by_cases hJ : J ∈ S2
          · exact (hmax J hJ).trans (le_max_right _ _)
          · have : ‖(sliceLast f k).coeff J‖ < ε / 2 := by simpa [S2] using hJ
            exact this.le.trans (le_max_left _ _)
        · refine ⟨ε / 2, half_lt_self hε, (half_pos hε).le, fun J => ?_⟩
          have hJ : J ∉ S2 := by
            rw [Finset.not_nonempty_iff_eq_empty.mp hS2]; exact Finset.notMem_empty J
          have : ‖(sliceLast f k).coeff J‖ < ε / 2 := by simpa [S2] using hJ
          exact this.le
      obtain ⟨δ, hδε, hδ0, hδ⟩ := hbound
      refine (norm_tsum_le_of_forall_le (tateEval_summable (sliceLast f k) x') hδ0
        fun J => ?_).trans_lt hδε
      rw [norm_mul]
      exact (mul_le_of_le_one_right (norm_nonneg _) (norm_monomial_le_one x' J)).trans (hδ J)
    have h0 := eq_zero_of_eval_zero_one
      (fun k => tateEval (sliceLast f k) (fun i => (x' i : K))) hslice_tend
      (fun t => by
        have hsnoc := tateEval_snoc f x' t
        dsimp only at hsnoc
        rw [← hsnoc]
        exact hall (Fin.snoc x' t)) k₀
    exact hx' h0

end TateRing

/-! ## Section 3: Disproof of Question 1 via Osgood's Counterexample on `ℚ_[3]` -/

section DisproofQ1

private instance factPrime3 : Fact (Nat.Prime 3) := ⟨by decide⟩

private theorem two_mul_padicValNat_three_factorial_le (k : ℕ) :
    2 * padicValNat 3 k.factorial ≤ k := by
  have h := padicValNat_factorial (p := 3) (n := k) (b := Nat.log 3 k + 1) (Nat.lt_succ_self _)
  rw [h]
  suffices hsuff : ∀ n : ℕ, 2 * (∑ i ∈ Finset.Ico 1 (n + 1), k / 3 ^ i) + k / 3 ^ n ≤ k by
    exact le_trans (Nat.le_add_right _ _) (hsuff (Nat.log 3 k))
  intro n
  induction n with
  | zero => simp
  | succ r ihr =>
    rw [Finset.sum_Ico_succ_top (by omega)]
    have hdiv : 3 * (k / 3 ^ (r + 1)) ≤ k / 3 ^ r := by
      rw [pow_succ, ← Nat.div_div_eq_div_mul]
      exact Nat.mul_div_le (k / 3 ^ r) 3
    omega

private theorem norm_add_eq_right_of_lt {E : Type*} [NormedAddCommGroup E] [IsUltrametricDist E]
    {a b : E} (h : ‖a‖ < ‖b‖) : ‖a + b‖ = ‖b‖ := by
  refine le_antisymm ((IsUltrametricDist.norm_add_le_max a b).trans (max_le h.le le_rfl)) ?_
  have h1 : ‖b‖ ≤ max ‖a + b‖ ‖-a‖ := by
    have hb : b = (a + b) + (-a) := by abel
    conv_lhs => rw [hb]
    exact IsUltrametricDist.norm_add_le_max (a + b) (-a)
  rw [norm_neg] at h1
  rcases le_max_iff.mp h1 with hle | hle
  · exact hle
  · exact absurd (h.trans_le hle) (lt_irrefl _)

private theorem norm_nat_coprime_three (u : ℕ) (hu : ¬ 3 ∣ u) : ‖(u : ℚ_[3])‖ = 1 := by
  have h3 : ‖(3 : ℚ_[3])‖ = (3 : ℝ)⁻¹ := by simpa using Padic.norm_p (p := 3)
  have hmod : u % 3 = 1 ∨ u % 3 = 2 := by omega
  have hu_eq : (u : ℚ_[3]) = (3 : ℚ_[3]) * ((u / 3 : ℕ) : ℚ_[3]) + ((u % 3 : ℕ) : ℚ_[3]) := by
    have hnat : u = 3 * (u / 3) + u % 3 := (Nat.div_add_mod u 3).symm
    exact_mod_cast hnat
  have hq : ‖(3 : ℚ_[3]) * ((u / 3 : ℕ) : ℚ_[3])‖ < 1 := by
    rw [norm_mul, h3]
    exact (mul_le_of_le_one_right (by norm_num)
      (norm_natCast_le_one (u / 3))).trans_lt (by norm_num)
  have hr : ‖((u % 3 : ℕ) : ℚ_[3])‖ = 1 := by
    rcases hmod with h1 | h2
    · rw [h1, Nat.cast_one, norm_one]
    · rw [h2, show ((2 : ℕ) : ℚ_[3]) = (3 : ℚ_[3]) + (-1 : ℚ_[3]) by norm_num]
      refine norm_add_eq_right_of_lt (by rw [h3, norm_neg, norm_one]; norm_num) |>.trans ?_
      rw [norm_neg, norm_one]
  rw [hu_eq]
  exact (norm_add_eq_right_of_lt (by rw [hr]; exact hq)).trans hr

private theorem norm_exp3_coeff_le (k : ℕ) :
    ‖((3 : ℚ_[3]) ^ k / (k.factorial : ℚ_[3]))‖ ≤ ((1 : ℝ) / 3) ^ (k / 2) := by
  rw [norm_div, norm_pow]
  have h3 : ‖(3 : ℚ_[3])‖ = (3 : ℝ)⁻¹ := by
    simpa using Padic.norm_p (p := 3)
  have hfac : ‖(k.factorial : ℚ_[3])‖ = (3 : ℝ) ^ (-(padicValNat 3 k.factorial : ℤ)) := by
    let v := padicValNat 3 k.factorial
    let u := k.factorial / 3 ^ v
    have hdvd : 3 ^ v ∣ k.factorial := pow_padicValNat_dvd
    have hsplit : 3 ^ v * u = k.factorial := Nat.mul_div_cancel' hdvd
    have hndvd : ¬ 3 ∣ u := by
      intro ⟨w, hw⟩
      have hdvd2 : 3 ^ (v + 1) ∣ k.factorial := by
        refine ⟨w, ?_⟩
        rw [← hsplit, hw, pow_succ]; ring
      have hle : v + 1 ≤ padicValNat 3 k.factorial :=
        (padicValNat_dvd_iff_le (Nat.factorial_ne_zero k)).mp hdvd2
      omega
    have hcast : (k.factorial : ℚ_[3]) = (3 : ℚ_[3]) ^ v * (u : ℚ_[3]) := by
      exact_mod_cast hsplit.symm
    rw [hcast, norm_mul, norm_pow, h3, norm_nat_coprime_three u hndvd, mul_one,
      zpow_neg, zpow_natCast, inv_pow]
  rw [h3, hfac]
  rw [show ((3 : ℝ)⁻¹) ^ k = (3 : ℝ) ^ (-(k : ℤ)) by
    rw [zpow_neg, zpow_natCast, inv_pow]]
  rw [← zpow_sub₀ (by norm_num : (3 : ℝ) ≠ 0)]
  rw [show ((1 : ℝ) / 3) ^ (k / 2) = (3 : ℝ) ^ (-((k / 2 : ℕ) : ℤ)) by
    rw [one_div, zpow_neg, zpow_natCast, inv_pow]]
  refine zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 3) ?_
  have hv := two_mul_padicValNat_three_factorial_le k
  omega

private noncomputable def exp3PS : PowerSeries ℚ_[3] :=
  PowerSeries.mk fun k => (3 : ℚ_[3]) ^ k / (k.factorial : ℚ_[3])

private theorem exp3PS_coeff (k : ℕ) :
    PowerSeries.coeff k exp3PS = (3 : ℚ_[3]) ^ k / (k.factorial : ℚ_[3]) :=
  PowerSeries.coeff_mk k _

private theorem exp3PS_derivative :
    PowerSeries.derivative ℚ_[3] exp3PS = (3 : ℚ_[3]) • exp3PS := by
  ext k
  rw [PowerSeries.coeff_derivative, map_smul, smul_eq_mul, exp3PS_coeff, exp3PS_coeff]
  have hfac : ((k + 1).factorial : ℚ_[3]) = ((k + 1 : ℕ) : ℚ_[3]) * (k.factorial : ℚ_[3]) := by
    rw [Nat.factorial_succ, Nat.cast_mul]
  have hk1 : ((k + 1 : ℕ) : ℚ_[3]) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)
  have hfk : (k.factorial : ℚ_[3]) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  rw [hfac, pow_succ]
  push_cast
  field_simp [hk1, hfk]

private theorem poly_coe_ps_injective {R : Type*} [Semiring R] :
    Function.Injective (fun p : Polynomial R => (p : PowerSeries R)) := by
  intro p q h
  ext k
  simpa [Polynomial.coeff_coe] using congr_arg (PowerSeries.coeff k) h

private theorem exp3PS_transcendental (r : ℕ) (p : Fin (r + 1) → Polynomial ℚ_[3])
    (h : ∑ j : Fin (r + 1), (p j : PowerSeries ℚ_[3]) * exp3PS ^ (j : ℕ) = 0) :
    ∀ j, p j = 0 := by
  induction r with
  | zero =>
    intro j
    have hj : j = 0 := Fin.eq_zero j
    subst hj
    have h0 : (p 0 : PowerSeries ℚ_[3]) = 0 := by
      rw [Fin.sum_univ_one] at h
      simpa only [Fin.val_zero, pow_zero, mul_one] using h
    exact poly_coe_ps_injective h0
  | succ m ih =>
    by_cases htop : p (Fin.last (m + 1)) = 0
    · intro j
      refine Fin.lastCases htop (fun i => ?_) j
      have h' : ∑ i : Fin (m + 1), (p i.castSucc : PowerSeries ℚ_[3]) * exp3PS ^ (i : ℕ) = 0 := by
        rw [Fin.sum_univ_castSucc, htop, Polynomial.coe_zero, zero_mul, add_zero] at h
        simpa using h
      exact ih (fun i => p i.castSucc) h' i
    · exfalso
      let Dp : Fin (m + 2) → Polynomial ℚ_[3] := fun j =>
        Polynomial.derivative (p j) + Polynomial.C (3 * (j : ℕ) : ℚ_[3]) * p j
      have hderiv : ∑ j : Fin (m + 2), (Dp j : PowerSeries ℚ_[3]) * exp3PS ^ (j : ℕ) = 0 := by
        have hd := congr_arg (PowerSeries.derivative ℚ_[3]) h
        rw [map_zero, map_sum] at hd
        rw [← hd]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Derivation.leibniz]
        have hdp : PowerSeries.derivative ℚ_[3] (p j : PowerSeries ℚ_[3]) =
            (Polynomial.derivative (p j) : PowerSeries ℚ_[3]) := by
          ext k; simp [PowerSeries.coeff_derivative, Polynomial.coeff_derivative]
        have hde : PowerSeries.derivative ℚ_[3] (exp3PS ^ (j : ℕ)) =
            PowerSeries.C (3 * (j : ℕ) : ℚ_[3]) * exp3PS ^ (j : ℕ) := by
          cases hj : (j : ℕ) with
          | zero => simp
          | succ t =>
            rw [Derivation.leibniz_pow, exp3PS_derivative]
            simp only [Nat.add_sub_cancel, nsmul_eq_mul]
            change ((t + 1 : ℕ) : PowerSeries ℚ_[3]) * (exp3PS ^ t * ((3 : ℚ_[3]) • exp3PS)) = _
            rw [Algebra.smul_def, PowerSeries.algebraMap_eq, pow_succ']
            have hC : PowerSeries.C (3 * ((t + 1 : ℕ) : ℚ_[3])) =
                PowerSeries.C (3 : ℚ_[3]) * ((t + 1 : ℕ) : PowerSeries ℚ_[3]) := by
              rw [map_mul, map_natCast]
            rw [hC]; ring
        rw [hdp, hde, smul_eq_mul, smul_eq_mul]
        simp only [Dp, Polynomial.coe_add, Polynomial.coe_mul, Polynomial.coe_C]
        ring
      let q_top : Polynomial ℚ_[3] := Dp (Fin.last (m + 1))
      let r_poly : Fin (m + 1) → Polynomial ℚ_[3] := fun i =>
        q_top * p i.castSucc - p (Fin.last (m + 1)) * Dp i.castSucc
      have helim : ∑ i : Fin (m + 1), (r_poly i : PowerSeries ℚ_[3]) * exp3PS ^ (i : ℕ) = 0 := by
        have h1 : (q_top : PowerSeries ℚ_[3]) *
            (∑ j : Fin (m + 2), (p j : PowerSeries ℚ_[3]) * exp3PS ^ (j : ℕ)) -
            (p (Fin.last (m + 1)) : PowerSeries ℚ_[3]) *
            (∑ j : Fin (m + 2), (Dp j : PowerSeries ℚ_[3]) * exp3PS ^ (j : ℕ)) = 0 := by
          rw [h, hderiv]; ring
        have ha : (∑ j : Fin (m + 2), (p j : PowerSeries ℚ_[3]) * exp3PS ^ (j : ℕ)) =
            (∑ i : Fin (m + 1), (p i.castSucc : PowerSeries ℚ_[3]) * exp3PS ^ (i : ℕ)) +
            (p (Fin.last (m + 1)) : PowerSeries ℚ_[3]) * exp3PS ^ (m + 1) :=
          Fin.sum_univ_castSucc _
        have hb : (∑ j : Fin (m + 2), (Dp j : PowerSeries ℚ_[3]) * exp3PS ^ (j : ℕ)) =
            (∑ i : Fin (m + 1), (Dp i.castSucc : PowerSeries ℚ_[3]) * exp3PS ^ (i : ℕ)) +
            (Dp (Fin.last (m + 1)) : PowerSeries ℚ_[3]) * exp3PS ^ (m + 1) :=
          Fin.sum_univ_castSucc _
        rw [ha, hb, mul_add, mul_add, Finset.mul_sum, Finset.mul_sum] at h1
        have hsum_eq : ∑ i : Fin (m + 1), (r_poly i : PowerSeries ℚ_[3]) * exp3PS ^ (i : ℕ) =
            (∑ i : Fin (m + 1),
              (q_top : PowerSeries ℚ_[3]) *
                ((p i.castSucc : PowerSeries ℚ_[3]) * exp3PS ^ (i : ℕ))) +
            (q_top : PowerSeries ℚ_[3]) *
              ((p (Fin.last (m + 1)) : PowerSeries ℚ_[3]) * exp3PS ^ (m + 1)) -
            ((∑ i : Fin (m + 1),
              (p (Fin.last (m + 1)) : PowerSeries ℚ_[3]) *
                ((Dp i.castSucc : PowerSeries ℚ_[3]) * exp3PS ^ (i : ℕ))) +
            (p (Fin.last (m + 1)) : PowerSeries ℚ_[3]) *
              ((Dp (Fin.last (m + 1)) : PowerSeries ℚ_[3]) * exp3PS ^ (m + 1))) := by
          have hsub : ∑ i : Fin (m + 1), (r_poly i : PowerSeries ℚ_[3]) * exp3PS ^ (i : ℕ) =
              (∑ i : Fin (m + 1),
                (q_top : PowerSeries ℚ_[3]) *
                  ((p i.castSucc : PowerSeries ℚ_[3]) * exp3PS ^ (i : ℕ))) -
              (∑ i : Fin (m + 1),
                (p (Fin.last (m + 1)) : PowerSeries ℚ_[3]) *
                  ((Dp i.castSucc : PowerSeries ℚ_[3]) * exp3PS ^ (i : ℕ))) := by
            rw [← Finset.sum_sub_distrib]
            refine Finset.sum_congr rfl fun i _ => ?_
            simp only [r_poly, Polynomial.coe_sub, Polynomial.coe_mul]; ring
          rw [hsub]; dsimp only [q_top]; ring
        rw [hsum_eq, h1]
      have hr0 : ∀ i : Fin (m + 1), r_poly i = 0 := ih r_poly helim
      have hlow0 : ∀ i : Fin (m + 1), p i.castSucc = 0 := by
        intro i
        by_contra hpi
        have hri := hr0 i
        let c_val : ℚ_[3] := (3 * ((m + 1 : ℕ) : ℚ_[3])) - (3 * (i : ℕ) : ℚ_[3])
        have hc_ne : c_val ≠ 0 := by
          have hlt : (i : ℕ) < m + 1 := i.isLt
          have hdiff : c_val = ((3 * (m + 1 - (i : ℕ)) : ℕ) : ℚ_[3]) := by
            simp only [c_val]; push_cast [Nat.cast_sub hlt.le]; ring
          rw [hdiff]
          exact Nat.cast_ne_zero.mpr (by omega)
        have hdeg_main : (Polynomial.C c_val * (p (Fin.last (m + 1)) * p i.castSucc)).natDegree =
            (p (Fin.last (m + 1))).natDegree + (p i.castSucc).natDegree := by
          rw [Polynomial.natDegree_C_mul hc_ne, Polynomial.natDegree_mul htop hpi]
        have hmain_ne : Polynomial.C c_val * (p (Fin.last (m + 1)) * p i.castSucc) ≠ 0 :=
          mul_ne_zero (Polynomial.C_ne_zero.mpr hc_ne) (mul_ne_zero htop hpi)
        have heq_neg : Polynomial.C c_val * (p (Fin.last (m + 1)) * p i.castSucc) =
            p (Fin.last (m + 1)) * Polynomial.derivative (p i.castSucc) -
              Polynomial.derivative (p (Fin.last (m + 1))) * p i.castSucc := by
          have hrew : r_poly i = Polynomial.C c_val * (p (Fin.last (m + 1)) * p i.castSucc) -
              (p (Fin.last (m + 1)) * Polynomial.derivative (p i.castSucc) -
                Polynomial.derivative (p (Fin.last (m + 1))) * p i.castSucc) := by
            simp only [r_poly, q_top, Dp, c_val, Fin.val_last, Fin.val_castSucc, map_sub]
            ring
          exact sub_eq_zero.mp (hrew ▸ hri)
        by_cases hz : p (Fin.last (m + 1)) * Polynomial.derivative (p i.castSucc) -
            Polynomial.derivative (p (Fin.last (m + 1))) * p i.castSucc = 0
        · exact hmain_ne (heq_neg.trans hz)
        · have h1 : (p (Fin.last (m + 1)) * Polynomial.derivative (p i.castSucc)).degree <
              ((p (Fin.last (m + 1))).natDegree + (p i.castSucc).natDegree : ℕ) := by
            by_cases hd : Polynomial.derivative (p i.castSucc) = 0
            · rw [hd, mul_zero, Polynomial.degree_zero]; exact WithBot.bot_lt_coe _
            · have hnd : (p i.castSucc).natDegree ≠ 0 := by
                intro h0
                rw [Polynomial.eq_C_of_natDegree_eq_zero h0, Polynomial.derivative_C] at hd
                exact hd rfl
              rw [Polynomial.degree_mul, Polynomial.degree_eq_natDegree htop,
                Polynomial.degree_eq_natDegree hd, ← Nat.cast_add]
              exact Nat.cast_lt.mpr (Nat.add_lt_add_left (Polynomial.natDegree_derivative_lt hnd) _)
          have h2 : (Polynomial.derivative (p (Fin.last (m + 1))) * p i.castSucc).degree <
              ((p (Fin.last (m + 1))).natDegree + (p i.castSucc).natDegree : ℕ) := by
            by_cases hd : Polynomial.derivative (p (Fin.last (m + 1))) = 0
            · rw [hd, zero_mul, Polynomial.degree_zero]; exact WithBot.bot_lt_coe _
            · have hnd : (p (Fin.last (m + 1))).natDegree ≠ 0 := by
                intro h0
                rw [Polynomial.eq_C_of_natDegree_eq_zero h0, Polynomial.derivative_C] at hd
                exact hd rfl
              rw [Polynomial.degree_mul, Polynomial.degree_eq_natDegree hd,
                Polynomial.degree_eq_natDegree hpi, ← Nat.cast_add]
              exact Nat.cast_lt.mpr
                (Nat.add_lt_add_right (Polynomial.natDegree_derivative_lt hnd) _)
          have hsub := (Polynomial.degree_sub_le _ _).trans_lt (max_lt h1 h2)
          rw [Polynomial.degree_eq_natDegree hz] at hsub
          have hlt := WithBot.coe_lt_coe.mp hsub
          rw [← heq_neg, hdeg_main] at hlt
          exact lt_irrefl _ hlt
      rw [Fin.sum_univ_castSucc] at h
      simp only [Fin.val_castSucc, Fin.val_last] at h
      have hsum0 : ∑ i : Fin (m + 1), (p i.castSucc : PowerSeries ℚ_[3]) * exp3PS ^ (i : ℕ) = 0 :=
        Finset.sum_eq_zero fun i _ => by rw [hlow0 i, Polynomial.coe_zero, zero_mul]
      rw [hsum0, zero_add] at h
      have hexp_ne : exp3PS ^ (m + 1) ≠ 0 := by
        intro h0
        have hc0 := congr_arg (PowerSeries.coeff 0) h0
        rw [map_zero, PowerSeries.coeff_zero_eq_constantCoeff, map_pow,
          ← PowerSeries.coeff_zero_eq_constantCoeff, exp3PS_coeff] at hc0
        simp at hc0
      have htop0 : (p (Fin.last (m + 1)) : PowerSeries ℚ_[3]) = 0 :=
        (mul_eq_zero.mp h).resolve_right hexp_ne
      exact htop (poly_coe_ps_injective htop0)

private noncomputable def exp3Tate : TateAlgebraO ℚ_[3] 2 where
  coeff I := if I 0 = 0 then (3 : ℚ_[3]) ^ (I 1) / ((I 1).factorial : ℚ_[3]) else 0
  norm_le_one I := by
    split_ifs
    · exact (norm_exp3_coeff_le (I 1)).trans (pow_le_one₀ (by norm_num) (by norm_num))
    · simp
  tendsto_zero := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    have ht : Tendsto (fun k : ℕ => ((1 : ℝ) / 3) ^ (k / 2)) atTop (nhds 0) := by
      have h1 : Tendsto (fun m : ℕ => ((1 : ℝ) / 3) ^ m) atTop (nhds 0) :=
        tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
      refine h1.comp ?_
      rw [Filter.tendsto_atTop_atTop]
      intro b; refine ⟨2 * b, fun n hn => by omega⟩
    obtain ⟨M, hM⟩ := (Filter.eventually_atTop.mp (ht.eventually (Iio_mem_nhds hε)))
    rw [Filter.eventually_cofinite]
    let S : Finset (Fin 2 →₀ ℕ) := (Finset.range M).image (fun k => Finsupp.single 1 k)
    refine S.finite_toSet.subset ?_
    intro I hI
    have hI' : ¬ ‖if I 0 = 0 then (3 : ℚ_[3]) ^ (I 1) / ((I 1).factorial : ℚ_[3]) else 0‖ < ε := by
      simpa [Real.dist_eq, abs_of_nonneg (norm_nonneg _)] using hI
    by_contra hInot
    apply hI'
    by_cases h0 : I 0 = 0
    · have hge : M ≤ I 1 := by
        by_contra hlt
        push Not at hlt
        apply hInot
        refine Finset.mem_image.mpr ⟨I 1, Finset.mem_range.mpr hlt, ?_⟩
        ext j; fin_cases j <;> simp [h0]
      rw [if_pos h0]
      exact (norm_exp3_coeff_le (I 1)).trans_lt (hM (I 1) hge)
    · rw [if_neg h0, norm_zero]; exact hε

private theorem tateEval_exp3Tate (x y : unitDiskSubring ℚ_[3]) :
    tateEval exp3Tate (fun j => (if j = 0 then (x : ℚ_[3]) else (y : ℚ_[3]))) =
      ∑' k : ℕ, ((3 : ℚ_[3]) ^ k / (k.factorial : ℚ_[3])) * (y : ℚ_[3]) ^ k := by
  unfold tateEval
  let emb : ℕ → (Fin 2 →₀ ℕ) := fun k => Finsupp.single 1 k
  have hemb : Function.Injective emb := fun a b h => by
    have := congr_arg (fun I : Fin 2 →₀ ℕ => I 1) h
    simpa [emb] using this
  let Fterm : (Fin 2 →₀ ℕ) → ℚ_[3] := fun I =>
    exp3Tate.coeff I * ∏ i : Fin 2, (if i = 0 then (x : ℚ_[3]) else (y : ℚ_[3])) ^ (I i)
  change (∑' I : Fin 2 →₀ ℕ, Fterm I) = _
  rw [← tsum_subtype_eq_of_support_subset (s := Set.range emb) (fun I hI => by
    have h0 : I 0 = 0 := by
      by_contra h0
      exact hI (by simp [Fterm, exp3Tate, h0])
    refine ⟨I 1, ?_⟩
    ext j; fin_cases j <;> simp [emb, h0])]
  rw [tsum_range Fterm hemb]
  refine tsum_congr fun k => ?_
  simp [Fterm, emb, exp3Tate, Fin.prod_univ_two]

private theorem disproof_question1 : ¬ Question1Hypersurface := by
  intro hQ1
  let F : Fin 3 → TateAlgebraO ℚ_[3] 2 := fun i =>
    if i = 0 then tateX 0
    else if i = 1 then tateX 0 * tateX 1
    else tateX 0 * tateX 1 * exp3Tate
  obtain ⟨G, ⟨I_nz, hI_nz⟩, hG⟩ := hQ1 ℚ_[3] 2 3 (by decide) F
  have hF0 : ∀ x y : unitDiskSubring ℚ_[3],
      tateEval (F 0) (fun j => (if j = 0 then (x : ℚ_[3]) else (y : ℚ_[3]))) = (x : ℚ_[3]) := by
    intro x y; simp [F, tateEval_X]
  have hF1 : ∀ x y : unitDiskSubring ℚ_[3],
      tateEval (F 1) (fun j => (if j = 0 then (x : ℚ_[3]) else (y : ℚ_[3]))) =
        (x : ℚ_[3]) * (y : ℚ_[3]) := by
    intro x y
    let xy : Fin 2 → unitDiskSubring ℚ_[3] := fun j => if j = 0 then x else y
    have hxy : (fun j : Fin 2 => (if j = 0 then (x : ℚ_[3]) else (y : ℚ_[3]))) =
        (fun j => (xy j : ℚ_[3])) := by funext j; dsimp [xy]; split_ifs <;> rfl
    rw [hxy]
    change tateEval (tateX 0 * tateX 1) (fun j => (xy j : ℚ_[3])) = _
    rw [tateEval_mul, tateEval_X, tateEval_X]; simp [xy]
  have hF2 : ∀ x y : unitDiskSubring ℚ_[3],
      tateEval (F 2) (fun j => (if j = 0 then (x : ℚ_[3]) else (y : ℚ_[3]))) =
        (x : ℚ_[3]) * (y : ℚ_[3]) *
          (∑' k : ℕ, ((3 : ℚ_[3]) ^ k / (k.factorial : ℚ_[3])) * (y : ℚ_[3]) ^ k) := by
    intro x y
    let xy : Fin 2 → unitDiskSubring ℚ_[3] := fun j => if j = 0 then x else y
    have hxy : (fun j : Fin 2 => (if j = 0 then (x : ℚ_[3]) else (y : ℚ_[3]))) =
        (fun j => (xy j : ℚ_[3])) := by funext j; dsimp [xy]; split_ifs <;> rfl
    rw [hxy]
    change tateEval (tateX 0 * tateX 1 * exp3Tate) (fun j => (xy j : ℚ_[3])) = _
    rw [tateEval_mul, tateEval_mul, tateEval_X, tateEval_X, ← hxy, tateEval_exp3Tate]
    simp [xy]
  let deg3 : (Fin 3 →₀ ℕ) → ℕ := fun I => I 0 + I 1 + I 2
  let layer (m : ℕ) : Finset (Fin 3 →₀ ℕ) :=
    (((Finset.range (m + 1) ×ˢ Finset.range (m + 1)) ×ˢ Finset.range (m + 1)).image
      (fun t => Finsupp.equivFunOnFinite.symm ![t.1.1, t.1.2, t.2])).filter (fun I => deg3 I = m)
  have hmem_layer : ∀ I m, I ∈ layer m ↔ deg3 I = m := by
    intro I m
    simp only [layer, Finset.mem_filter, Finset.mem_image, Finset.mem_product, Finset.mem_range]
    refine ⟨fun h => h.2, fun h => ?_⟩
    have hdeg : I 0 + I 1 + I 2 = m := h
    refine ⟨⟨((I 0, I 1), I 2), ⟨⟨by dsimp; omega, by dsimp; omega⟩, by dsimp; omega⟩, ?_⟩, h⟩
    ext j; fin_cases j <;> simp
  let E_val (y : unitDiskSubring ℚ_[3]) : ℚ_[3] :=
    ∑' k : ℕ, ((3 : ℚ_[3]) ^ k / (k.factorial : ℚ_[3])) * (y : ℚ_[3]) ^ k
  have hE_norm : ∀ y : unitDiskSubring ℚ_[3], ‖E_val y‖ ≤ 1 := by
    intro y
    have := norm_tateEval_le_one exp3Tate (fun j => if j = 0 then 0 else y)
    have hxy : (fun j : Fin 2 =>
        ((if j = 0 then (0 : unitDiskSubring ℚ_[3]) else y : unitDiskSubring ℚ_[3]) : ℚ_[3])) =
        (fun j => if j = 0 then ((0 : unitDiskSubring ℚ_[3]) : ℚ_[3]) else (y : ℚ_[3])) := by
      funext j; split_ifs <;> rfl
    rw [hxy, tateEval_exp3Tate] at this
    exact this
  let cm (y : unitDiskSubring ℚ_[3]) (m : ℕ) : ℚ_[3] :=
    ∑ I ∈ layer m, G.coeff I * (y : ℚ_[3]) ^ (I 1 + I 2) * (E_val y) ^ (I 2)
  have hcm_zero : ∀ (y : unitDiskSubring ℚ_[3]) (m : ℕ), cm y m = 0 := by
    intro y
    refine eq_zero_of_eval_zero_one (cm y) ?_ ?_
    · rw [Metric.tendsto_nhds]
      intro ε hε
      have hlt : ∀ᶠ I in cofinite, ‖G.coeff I‖ < ε := G.tendsto_zero.eventually (Iio_mem_nhds hε)
      rw [Filter.eventually_cofinite] at hlt
      classical
      let S : Finset ℕ := hlt.toFinset.image deg3
      rw [Filter.eventually_cofinite]
      refine S.finite_toSet.subset ?_
      intro m hm
      have hm' : ¬ ‖cm y m‖ < ε := by
        simpa [Real.dist_eq, abs_of_nonneg (norm_nonneg _)] using hm
      by_contra hmS
      apply hm'
      by_cases hne : (layer m).Nonempty
      · obtain ⟨I₁, hI₁, hmax⟩ := Finset.exists_max_image (layer m)
          (fun I => ‖G.coeff I * (y : ℚ_[3]) ^ (I 1 + I 2) * (E_val y) ^ (I 2)‖) hne
        refine (IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg
          (norm_nonneg _) hmax).trans_lt ?_
        have hnot : I₁ ∉ hlt.toFinset := by
          intro hmem
          apply hmS
          exact Finset.mem_image.mpr ⟨I₁, hmem, (hmem_layer I₁ m).mp hI₁⟩
        have hI₁lt : ‖G.coeff I₁‖ < ε := by simpa using hnot
        rw [norm_mul, norm_mul, norm_pow, norm_pow]
        have h1 : ‖(y : ℚ_[3])‖ ^ (I₁ 1 + I₁ 2) ≤ 1 := pow_le_one₀ (norm_nonneg _) y.2
        have h2 : ‖E_val y‖ ^ (I₁ 2) ≤ 1 := pow_le_one₀ (norm_nonneg _) (hE_norm y)
        exact (mul_le_of_le_one_right
          (mul_nonneg (norm_nonneg _) (pow_nonneg (norm_nonneg _) _)) h2).trans_lt
          ((mul_le_of_le_one_right (norm_nonneg _) h1).trans_lt hI₁lt)
      · simp [cm, Finset.not_nonempty_iff_eq_empty.mp hne, hε]
    · intro x
      let xy : Fin 2 → unitDiskSubring ℚ_[3] := fun j => if j = 0 then x else y
      have hxy : (fun j : Fin 2 => (xy j : ℚ_[3])) =
          (fun j => if j = 0 then (x : ℚ_[3]) else (y : ℚ_[3])) := by
        funext j; dsimp [xy]; split_ifs <;> rfl
      have hGx := hG xy
      let w : Fin 3 → unitDiskSubring ℚ_[3] := fun i =>
        ⟨tateEval (F i) (fun j => (xy j : ℚ_[3])), norm_tateEval_le_one (F i) xy⟩
      have hw0 : (w 0 : ℚ_[3]) = (x : ℚ_[3]) := by
        dsimp [w]; rw [hxy]; exact hF0 x y
      have hw1 : (w 1 : ℚ_[3]) = (x : ℚ_[3]) * (y : ℚ_[3]) := by
        dsimp [w]; rw [hxy]; exact hF1 x y
      have hw2 : (w 2 : ℚ_[3]) = (x : ℚ_[3]) * (y : ℚ_[3]) * E_val y := by
        dsimp [w]; rw [hxy]; exact hF2 x y
      have hterm : ∀ I : Fin 3 →₀ ℕ,
          G.coeff I * ∏ i : Fin 3, (w i : ℚ_[3]) ^ (I i) =
            (G.coeff I * (y : ℚ_[3]) ^ (I 1 + I 2) * (E_val y) ^ (I 2)) *
              (x : ℚ_[3]) ^ (deg3 I) := by
        intro I
        rw [Fin.prod_univ_three, hw0, hw1, hw2]
        simp only [deg3, mul_pow, pow_add]
        ring
      have hsumG : Summable (fun I : Fin 3 →₀ ℕ =>
          G.coeff I * ∏ i : Fin 3, (w i : ℚ_[3]) ^ (I i)) :=
        tateEval_summable G w
      have hfib : (∑' m : ℕ, cm y m * (x : ℚ_[3]) ^ m) =
          ∑' I : Fin 3 →₀ ℕ, G.coeff I * ∏ i : Fin 3, (w i : ℚ_[3]) ^ (I i) := by
        let eSig : (Σ m : ℕ, {I : Fin 3 →₀ ℕ // deg3 I = m}) ≃ (Fin 3 →₀ ℕ) :=
          Equiv.sigmaFiberEquiv deg3
        have hsum_sig : Summable (fun s : Σ m : ℕ, {I : Fin 3 →₀ ℕ // deg3 I = m} =>
            G.coeff s.2.1 * ∏ i : Fin 3, (w i : ℚ_[3]) ^ (s.2.1 i)) :=
          hsumG.comp_injective eSig.injective
        rw [← eSig.tsum_eq]
        change (∑' m : ℕ, cm y m * (x : ℚ_[3]) ^ m) =
          ∑' s : Σ m : ℕ, {I : Fin 3 →₀ ℕ // deg3 I = m},
            G.coeff s.2.1 * ∏ i : Fin 3, (w i : ℚ_[3]) ^ (s.2.1 i)
        rw [hsum_sig.tsum_sigma' (fun m =>
          summable_of_ne_finset_zero (s := (layer m).subtype (fun I => deg3 I = m))
            (fun ⟨I, hI⟩ hnot => absurd (Finset.mem_subtype.mpr ((hmem_layer I m).mpr hI)) hnot))]
        congr 1; funext m
        simp only [cm, Finset.sum_mul]
        rw [tsum_eq_sum (s := (layer m).subtype (fun I => deg3 I = m))]
        · refine Finset.sum_bij (fun I hI => ⟨I, (hmem_layer I m).mp hI⟩)
            (fun I hI => Finset.mem_subtype.mpr hI)
            (fun I₁ _ I₂ _ h => congr_arg Subtype.val h)
            (fun ⟨I, hI⟩ _ => ⟨I, (hmem_layer I m).mpr hI, rfl⟩)
            (fun I hI => by rw [hterm I, (hmem_layer I m).mp hI])
        · intro ⟨I, hI⟩ hnot
          exfalso; apply hnot
          exact Finset.mem_subtype.mpr ((hmem_layer I m).mpr hI)
      rw [hfib]
      exact hGx
  let m₀ := deg3 I_nz
  let p_poly : Fin (m₀ + 1) → Polynomial ℚ_[3] := fun c =>
    ∑ b ∈ Finset.range (m₀ + 1 - (c : ℕ)),
      Polynomial.C (G.coeff (Finsupp.equivFunOnFinite.symm ![m₀ - b - (c : ℕ), b, (c : ℕ)])) *
        Polynomial.X ^ (b + (c : ℕ))
  let H_ps : PowerSeries ℚ_[3] :=
    ∑ c : Fin (m₀ + 1), (p_poly c : PowerSeries ℚ_[3]) * exp3PS ^ (c : ℕ)
  let exp3_1d : TateAlgebraO ℚ_[3] 1 :=
    { coeff := fun J => (3 : ℚ_[3]) ^ (J 0) / ((J 0).factorial : ℚ_[3])
      norm_le_one := fun J =>
        (norm_exp3_coeff_le (J 0)).trans (pow_le_one₀ (by norm_num) (by norm_num))
      tendsto_zero := by
        have he : Function.Injective (fun J : Fin 1 →₀ ℕ => J 0) := fun J₁ J₂ h =>
          Finsupp.ext fun i => by fin_cases i; exact h
        have ht : Tendsto (fun k : ℕ => ((1 : ℝ) / 3) ^ (k / 2)) cofinite (nhds 0) := by
          rw [Nat.cofinite_eq_atTop]
          have h1 : Tendsto (fun m : ℕ => ((1 : ℝ) / 3) ^ m) atTop (nhds 0) :=
            tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
          exact h1.comp (Filter.tendsto_atTop_atTop.mpr fun b => ⟨2 * b, fun n hn => by omega⟩)
        exact tendsto_cofinite_of_norm_le (fun _ => norm_nonneg _)
          (fun J => norm_exp3_coeff_le (J 0))
          (ht.comp he.tendsto_cofinite) }
  let H_tate : TateAlgebraO ℚ_[3] 1 :=
    ∑ I ∈ layer m₀,
      (⟨G.coeff I, G.norm_le_one I⟩ : unitDiskSubring ℚ_[3]) •
        (tateX 0 ^ (I 1 + I 2) * exp3_1d ^ (I 2))
  have hH_eval : ∀ y : unitDiskSubring ℚ_[3],
      tateEval H_tate (fun _ => (y : ℚ_[3])) = 0 := by
    intro y
    have hE1 : tateEval exp3_1d (fun _ => (y : ℚ_[3])) = E_val y := by
      unfold tateEval E_val
      let e1 : ℕ ≃ (Fin 1 →₀ ℕ) :=
        { toFun := fun k => Finsupp.single 0 k
          invFun := fun J => J 0
          left_inv := fun k => by simp
          right_inv := fun J => Finsupp.ext fun i => by fin_cases i; simp }
      rw [← e1.tsum_eq]
      congr 1; funext k; simp [e1, exp3_1d]
    have hval : (tateEvalAlgHom (fun _ : Fin 1 => y) H_tate : ℚ_[3]) = cm y m₀ := by
      simp only [H_tate, map_sum, Algebra.smul_def, map_mul, map_pow, tateEvalAlgHom,
        AlgHom.coe_mk, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk,
        AddSubmonoidClass.coe_finsetSum]
      refine Finset.sum_congr rfl fun I _ => ?_
      change tateEval (tateConst ⟨G.coeff I, G.norm_le_one I⟩) _ *
          (tateEval (tateX 0) _ ^ (I 1 + I 2) * tateEval exp3_1d _ ^ (I 2)) = _
      rw [tateEval_const, tateEval_X, hE1]; ring
    change (tateEvalAlgHom (fun _ : Fin 1 => y) H_tate : ℚ_[3]) = 0
    rw [hval, hcm_zero y m₀]
  have hH_tate_zero : H_tate = 0 := by
    by_contra hne
    obtain ⟨y, hy⟩ := exists_eval_ne_zero H_tate hne
    have hy0 : tateEval H_tate (fun _ => (y 0 : ℚ_[3])) = 0 := hH_eval (y 0)
    have hfun : (fun i : Fin 1 => (y i : ℚ_[3])) = (fun _ => (y 0 : ℚ_[3])) := by
      funext i; fin_cases i; rfl
    rw [hfun] at hy
    exact hy hy0
  let toPS1 : TateAlgebraO ℚ_[3] 1 →+* PowerSeries ℚ_[3] :=
    { toFun := fun f => PowerSeries.mk fun k => f.coeff (Finsupp.single 0 k)
      map_one' := by
        ext k
        rw [PowerSeries.coeff_mk, tate_coeff_one, PowerSeries.coeff_one]
        by_cases hk : k = 0 <;> simp [hk]
      map_mul' := fun f g => by
        ext k
        rw [PowerSeries.coeff_mk, tate_coeff_mul, PowerSeries.coeff_mul]
        simp only [PowerSeries.coeff_mk]
        let e : (ℕ × ℕ) → (Fin 1 →₀ ℕ) × (Fin 1 →₀ ℕ) :=
          fun p => (Finsupp.single 0 p.1, Finsupp.single 0 p.2)
        refine (Finset.sum_bij (fun p _ => e p) ?_ ?_ ?_ ?_).symm
        · intro p hp
          rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
          rw [mem_antidiag_iff]
          exact Finsupp.ext fun i => by fin_cases i; simp [e, hp]
        · intro p₁ _ p₂ _ h
          have h1 := congr_arg (fun q : (Fin 1 →₀ ℕ) × (Fin 1 →₀ ℕ) => q.1 0) h
          have h2 := congr_arg (fun q : (Fin 1 →₀ ℕ) × (Fin 1 →₀ ℕ) => q.2 0) h
          ext
          · simpa [e] using h1
          · simpa [e] using h2
        · intro q hq
          rw [mem_antidiag_iff] at hq
          refine ⟨(q.1 0, q.2 0), ?_, ?_⟩
          · rw [Finset.HasAntidiagonal.mem_antidiagonal]
            have := congr_arg (fun I : Fin 1 →₀ ℕ => I 0) hq
            simpa using this
          · exact Prod.ext (Finsupp.ext fun i => by fin_cases i; simp [e])
              (Finsupp.ext fun i => by fin_cases i; simp [e])
        · intro p _; rfl
      map_zero' := by ext k; simp [tate_coeff_zero]
      map_add' := fun f g => by ext k; simp [tate_coeff_add] }
  have htoPS_coeff : ∀ (f : TateAlgebraO ℚ_[3] 1) (k : ℕ),
      PowerSeries.coeff k (toPS1 f) = f.coeff (Finsupp.single 0 k) := by
    intro f k
    exact PowerSeries.coeff_mk k (fun n => f.coeff (Finsupp.single 0 n))
  have htoPS_exp : toPS1 exp3_1d = exp3PS := by
    ext k; rw [htoPS_coeff, exp3PS_coeff]; simp [exp3_1d]
  have htoPS_X : toPS1 (tateX 0) = PowerSeries.X := by
    ext k
    rw [htoPS_coeff, PowerSeries.coeff_X]
    simp only [tateX]
    by_cases hk : k = 1
    · subst hk; simp
    · rw [if_neg hk, if_neg]
      intro h
      have := congr_arg (fun I : Fin 1 →₀ ℕ => I 0) h
      simp at this; exact hk this
  have htoPS_const : ∀ c : unitDiskSubring ℚ_[3],
      toPS1 (tateConst c) = PowerSeries.C (c : ℚ_[3]) := by
    intro c; ext k
    rw [htoPS_coeff, PowerSeries.coeff_C]
    simp only [tateConst]
    by_cases hk : k = 0 <;> simp [hk]
  have hH_ps_eq : toPS1 H_tate = H_ps := by
    simp only [H_tate, map_sum, Algebra.smul_def, map_mul, map_pow]
    change ∑ I ∈ layer m₀,
        toPS1 (tateConst ⟨G.coeff I, G.norm_le_one I⟩) *
          (toPS1 (tateX 0) ^ (I 1 + I 2) * toPS1 exp3_1d ^ (I 2)) = H_ps
    simp_rw [htoPS_const, htoPS_X, htoPS_exp]
    have hcoe_sum : ∀ (s : Finset ℕ) (f : ℕ → Polynomial ℚ_[3]),
        ((∑ b ∈ s, f b : Polynomial ℚ_[3]) : PowerSeries ℚ_[3]) =
          ∑ b ∈ s, (f b : PowerSeries ℚ_[3]) := by
      intro s f
      classical
      refine Finset.induction_on s ?_ ?_
      · simp [Polynomial.coe_zero]
      · intro a t ha ih
        rw [Finset.sum_insert ha, Finset.sum_insert ha, Polynomial.coe_add, ih]
    have hH_ps_rw : H_ps = ∑ c : Fin (m₀ + 1), ∑ b ∈ Finset.range (m₀ + 1 - (c : ℕ)),
        PowerSeries.C (G.coeff (Finsupp.equivFunOnFinite.symm ![m₀ - b - (c : ℕ), b, (c : ℕ)])) *
          PowerSeries.X ^ (b + (c : ℕ)) * exp3PS ^ (c : ℕ) := by
      simp only [H_ps, p_poly]
      refine Finset.sum_congr rfl fun c _ => ?_
      rw [hcoe_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun b _ => by
        simp only [Polynomial.coe_mul, Polynomial.coe_C, Polynomial.coe_pow, Polynomial.coe_X]
    rw [hH_ps_rw, Finset.sum_sigma']
    refine Finset.sum_bij
      (fun I hI => ⟨⟨I 2, by have := (hmem_layer I m₀).mp hI; simp [deg3] at this; omega⟩, I 1⟩)
      ?_ ?_ ?_ ?_
    · intro I hI
      have hdeg := (hmem_layer I m₀).mp hI
      simp only [deg3] at hdeg
      simp only [Finset.mem_sigma, Finset.mem_univ, Finset.mem_range, true_and]
      omega
    · intro I₁ hI₁ I₂ hI₂ h
      have hd1 := (hmem_layer I₁ m₀).mp hI₁
      have hd2 := (hmem_layer I₂ m₀).mp hI₂
      simp only [deg3] at hd1 hd2
      have h2 : I₁ 2 = I₂ 2 := by
        have := congr_arg (fun s : Σ _ : Fin (m₀ + 1), ℕ => (s.1 : ℕ)) h
        simpa using this
      have h1 : I₁ 1 = I₂ 1 := by
        have := congr_arg Sigma.snd h
        simpa using this
      have h0 : I₁ 0 = I₂ 0 := by omega
      ext j; fin_cases j
      · exact h0
      · exact h1
      · exact h2
    · intro ⟨c, b⟩ hcb
      simp only [Finset.mem_sigma, Finset.mem_univ, Finset.mem_range, true_and] at hcb
      let I : Fin 3 →₀ ℕ := Finsupp.equivFunOnFinite.symm ![m₀ - b - (c : ℕ), b, (c : ℕ)]
      refine ⟨I, ?_, ?_⟩
      · rw [hmem_layer]
        have hI0 : I 0 = m₀ - b - (c : ℕ) := by simp [I]
        have hI1 : I 1 = b := by simp [I]
        have hI2 : I 2 = (c : ℕ) := by simp [I]
        dsimp only [deg3]
        rw [hI0, hI1, hI2]
        omega
      · ext <;> simp [I]
    · intro I hI
      have hd := (hmem_layer I m₀).mp hI
      simp only [deg3] at hd
      have hIeq : Finsupp.equivFunOnFinite.symm ![m₀ - I 1 - I 2, I 1, I 2] = I := by
        ext j; fin_cases j
        · simp; omega
        · simp
        · simp
      rw [hIeq]; ring
  have hH_ps_zero : H_ps = 0 := by rw [← hH_ps_eq, hH_tate_zero, map_zero]
  have hp0 := exp3PS_transcendental m₀ p_poly hH_ps_zero
  have hc_lt : I_nz 2 < m₀ + 1 := by simp [m₀, deg3]
  have hpc := congr_arg (Polynomial.coeff · (I_nz 1 + I_nz 2)) (hp0 ⟨I_nz 2, hc_lt⟩)
  simp only [p_poly, Polynomial.coeff_zero, Polynomial.finsetSum_coeff,
    Polynomial.coeff_C_mul, Polynomial.coeff_X_pow] at hpc
  rw [Finset.sum_eq_single (I_nz 1)] at hpc
  · simp only [↓reduceIte, mul_one] at hpc
    have hIeq : Finsupp.equivFunOnFinite.symm ![m₀ - I_nz 1 - I_nz 2, I_nz 1, I_nz 2] = I_nz := by
      ext j; fin_cases j
      · simp [m₀, deg3]; omega
      · simp
      · simp
    rw [hIeq] at hpc
    exact hI_nz hpc
  · intro b _ hb
    rw [if_neg (by omega), mul_zero]
  · intro hnot
    exfalso; apply hnot
    rw [Finset.mem_range]
    simp [m₀, deg3]; omega

end DisproofQ1

/-! ## Section 4: Nagata Shear, Weierstrass Division, and Tate Noether Normalization -/

section TateNoether

private def totalDeg {d : ℕ} (I : Fin d →₀ ℕ) : ℕ :=
  ∑ i : Fin d, I i

private theorem totalDeg_zero {d : ℕ} : totalDeg (0 : Fin d →₀ ℕ) = 0 := by
  simp [totalDeg]

private theorem totalDeg_add {d : ℕ} (I J : Fin d →₀ ℕ) :
    totalDeg (I + J) = totalDeg I + totalDeg J := by
  simp [totalDeg, Finset.sum_add_distrib]

private theorem apply_le_totalDeg {d : ℕ} (I : Fin d →₀ ℕ) (i : Fin d) :
    I i ≤ totalDeg I :=
  Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)

private noncomputable def boxDeg (d B : ℕ) : Finset (Fin d →₀ ℕ) :=
  (Fintype.piFinset fun _ : Fin d => Finset.range (B + 1)).image Finsupp.equivFunOnFinite.symm

private theorem mem_boxDeg_iff {d B : ℕ} {I : Fin d →₀ ℕ} :
    I ∈ boxDeg d B ↔ ∀ i : Fin d, I i ≤ B := by
  simp only [boxDeg, Finset.mem_image, Fintype.mem_piFinset, Finset.mem_range]
  refine ⟨?_, ?_⟩
  · rintro ⟨f, hf, rfl⟩ i
    have := hf i
    change f i ≤ B
    omega
  · intro h
    refine ⟨fun i => I i, fun i => Nat.lt_succ_of_le (h i), ?_⟩
    ext i; simp

private theorem mem_boxDeg_of_totalDeg_le {d B : ℕ} {I : Fin d →₀ ℕ} (h : totalDeg I ≤ B) :
    I ∈ boxDeg d B :=
  mem_boxDeg_iff.mpr fun i => (apply_le_totalDeg I i).trans h

private theorem coeff_tateX_pow {K : Type u} [NormedField K] [IsUltrametricDist K] {d : ℕ}
    (i : Fin d) (k : ℕ) (I : Fin d →₀ ℕ) :
    (tateX (K := K) i ^ k).coeff I = if I = Finsupp.single i k then 1 else 0 := by
  induction k generalizing I with
  | zero =>
    rw [pow_zero, tate_coeff_one, Finsupp.single_zero]
  | succ m ih =>
    rw [pow_succ, tate_coeff_mul]
    by_cases hI : I = Finsupp.single i (m + 1)
    · subst hI
      rw [if_pos rfl, Finset.sum_eq_single (Finsupp.single i m, Finsupp.single i 1)]
      · rw [ih, if_pos rfl, one_mul]
        simp [tateX]
      · intro p hp hne
        rw [mem_antidiag_iff] at hp
        by_cases h2 : p.2 = Finsupp.single i 1
        · have h1 : p.1 = Finsupp.single i m := by
            ext j
            have hpj := congr_arg (fun f : Fin d →₀ ℕ => f j) hp
            simp only [Finsupp.add_apply, h2, Finsupp.single_apply] at hpj ⊢
            split_ifs at hpj ⊢ <;> omega
          exact absurd (Prod.ext h1 h2) hne
        · simp [tateX, h2]
      · intro hnot
        exfalso; apply hnot
        rw [mem_antidiag_iff, ← Finsupp.single_add]
    · rw [if_neg hI]
      refine Finset.sum_eq_zero fun p hp => ?_
      rw [mem_antidiag_iff] at hp
      rw [ih]
      change (if p.1 = Finsupp.single i m then (1 : K) else 0) *
          (if p.2 = Finsupp.single i 1 then (1 : K) else 0) = 0
      split_ifs with h1 h2
      · exfalso; apply hI
        rw [← hp, h1, h2, ← Finsupp.single_add]
      · simp
      · simp
      · simp

private noncomputable def embedInit {K : Type u} [NormedField K] [IsUltrametricDist K] {r : ℕ} :
    TateAlgebraO K r →ₐ[unitDiskSubring K] TateAlgebraO K (r + 1) where
  toFun f :=
    { coeff := fun I => if I (Fin.last r) = 0 then f.coeff (initFinsupp I) else 0
      norm_le_one := fun I => by split_ifs; exact f.norm_le_one _; simp
      tendsto_zero := by
        rw [Metric.tendsto_nhds]
        intro ε hε
        have hf := f.tendsto_zero.eventually (Iio_mem_nhds hε)
        rw [Filter.eventually_cofinite] at hf ⊢
        classical
        let S : Finset (Fin (r + 1) →₀ ℕ) := hf.toFinset.image (fun J => snocFinsupp J 0)
        refine S.finite_toSet.subset ?_
        intro I hI
        have hI' : ¬ ‖if I (Fin.last r) = 0 then f.coeff (initFinsupp I) else 0‖ < ε := by
          simpa [Real.dist_eq, abs_of_nonneg (norm_nonneg _)] using hI
        by_contra hnot
        apply hI'
        by_cases hz : I (Fin.last r) = 0
        · rw [if_pos hz]
          have hJ : initFinsupp I ∉ hf.toFinset := by
            intro hmem; apply hnot
            refine Finset.mem_image.mpr ⟨initFinsupp I, hmem, ?_⟩
            rw [← hz, snocFinsupp_init_last]
          simpa using hJ
        · rw [if_neg hz, norm_zero]; exact hε }
  map_one' := tate_ext fun I => by
    change (if I (Fin.last r) = 0 then (1 : TateAlgebraO K r).coeff (initFinsupp I) else 0) =
      if I = 0 then 1 else 0
    rw [tate_coeff_one]
    by_cases hI : I = 0
    · subst hI
      have h0 : initFinsupp (0 : Fin (r + 1) →₀ ℕ) = 0 := by ext i; simp [initFinsupp]
      simp [h0]
    · rw [if_neg hI]
      split_ifs with hz hinit
      · exfalso; apply hI
        rw [← snocFinsupp_init_last I, hinit, hz]
        ext j; refine Fin.lastCases ?_ ?_ j <;> simp [snocFinsupp]
      · rfl
      · rfl
  map_mul' f g := tate_ext fun I => by
    change (if I (Fin.last r) = 0 then (f * g).coeff (initFinsupp I) else 0) =
      ∑ p ∈ Finset.HasAntidiagonal.antidiagonal I,
        (if p.1 (Fin.last r) = 0 then f.coeff (initFinsupp p.1) else 0) *
        (if p.2 (Fin.last r) = 0 then g.coeff (initFinsupp p.2) else 0)
    by_cases hz : I (Fin.last r) = 0
    · rw [if_pos hz, tate_coeff_mul]
      refine Finset.sum_bij (fun q _ => (snocFinsupp q.1 0, snocFinsupp q.2 0)) ?_ ?_ ?_ ?_
      · intro q hq
        rw [mem_antidiag_iff] at hq ⊢
        ext j; refine Fin.lastCases ?_ ?_ j
        · simp [snocFinsupp, hz]
        · intro i
          have := congr_arg (fun a : Fin r →₀ ℕ => a i) hq
          simpa [snocFinsupp, initFinsupp] using this
      · intro q₁ _ q₂ _ h
        exact Prod.ext
          (by simpa [initFinsupp_snoc] using congr_arg (fun p => initFinsupp p.1) h)
          (by simpa [initFinsupp_snoc] using congr_arg (fun p => initFinsupp p.2) h)
      · intro p hp
        rw [mem_antidiag_iff] at hp
        have hp_last : p.1 (Fin.last r) + p.2 (Fin.last r) = 0 := by
          have := congr_arg (fun a : Fin (r + 1) →₀ ℕ => a (Fin.last r)) hp
          simpa [hz] using this
        have h1 : p.1 (Fin.last r) = 0 := by omega
        have h2 : p.2 (Fin.last r) = 0 := by omega
        refine ⟨(initFinsupp p.1, initFinsupp p.2), ?_, ?_⟩
        · rw [mem_antidiag_iff]
          ext i
          have := congr_arg (fun a : Fin (r + 1) →₀ ℕ => a i.castSucc) hp
          simpa [initFinsupp] using this
        · exact Prod.ext (by rw [← h1, snocFinsupp_init_last]) (by rw [← h2, snocFinsupp_init_last])
      · intro q _
        simp [snocFinsupp_last, initFinsupp_snoc]
    · rw [if_neg hz]
      symm
      refine Finset.sum_eq_zero fun p hp => ?_
      rw [mem_antidiag_iff] at hp
      split_ifs with h1 h2
      · exfalso; apply hz
        have := congr_arg (fun a : Fin (r + 1) →₀ ℕ => a (Fin.last r)) hp
        simp [h1, h2] at this; exact this.symm
      · simp
      · simp
      · simp
  map_zero' := tate_ext fun I => by simp [tate_coeff_zero]
  map_add' f g := tate_ext fun I => by
    change (if I (Fin.last r) = 0 then f.coeff (initFinsupp I) + g.coeff (initFinsupp I) else 0) =
      (if I (Fin.last r) = 0 then f.coeff (initFinsupp I) else 0) +
      (if I (Fin.last r) = 0 then g.coeff (initFinsupp I) else 0)
    split_ifs <;> simp
  commutes' c := tate_ext fun I => by
    change (if I (Fin.last r) = 0 then (if initFinsupp I = 0 then (c : K) else 0) else 0) =
      if I = 0 then (c : K) else 0
    by_cases hI : I = 0
    · subst hI
      have h0 : initFinsupp (0 : Fin (r + 1) →₀ ℕ) = 0 := by ext i; simp [initFinsupp]
      simp [h0]
    · rw [if_neg hI]
      split_ifs with hz hinit
      · exfalso; apply hI
        rw [← snocFinsupp_init_last I, hinit, hz]
        ext j; refine Fin.lastCases ?_ ?_ j <;> simp [snocFinsupp]
      · rfl
      · rfl

private theorem coeff_embedInit_mul_X_pow {K : Type u} [NormedField K] [IsUltrametricDist K]
    {r : ℕ} (f : TateAlgebraO K r) (k : ℕ) (I : Fin (r + 1) →₀ ℕ) :
    (embedInit f * tateX (Fin.last r) ^ k).coeff I =
      if I (Fin.last r) = k then f.coeff (initFinsupp I) else 0 := by
  rw [tate_coeff_mul]
  by_cases hk : I (Fin.last r) = k
  · rw [if_pos hk,
      Finset.sum_eq_single (snocFinsupp (initFinsupp I) 0, Finsupp.single (Fin.last r) k)]
    · rw [coeff_tateX_pow, if_pos rfl, mul_one]
      change (if snocFinsupp (initFinsupp I) 0 (Fin.last r) = 0 then _ else 0) = _
      simp [snocFinsupp_last, initFinsupp_snoc]
    · intro p hp hne
      rw [mem_antidiag_iff] at hp
      rw [coeff_tateX_pow]
      split_ifs with h2
      · exfalso; apply hne
        refine Prod.ext ?_ h2
        ext j; refine Fin.lastCases ?_ ?_ j
        · have := congr_arg (fun a : Fin (r + 1) →₀ ℕ => a (Fin.last r)) hp
          simp only [Finsupp.add_apply, h2, Finsupp.single_eq_same, hk, snocFinsupp_last] at this ⊢
          omega
        · intro i
          have := congr_arg (fun a : Fin (r + 1) →₀ ℕ => a i.castSucc) hp
          have hne_last : i.castSucc ≠ Fin.last r := (Fin.castSucc_lt_last i).ne
          rw [h2, Finsupp.add_apply, Finsupp.single_eq_of_ne hne_last, add_zero] at this
          simpa [snocFinsupp, initFinsupp] using this
      · simp
    · intro hnot; exfalso; apply hnot
      rw [mem_antidiag_iff]
      ext j; refine Fin.lastCases ?_ ?_ j
      · simp [snocFinsupp_last, hk]
      · intro i
        simp [snocFinsupp, initFinsupp]
  · rw [if_neg hk]
    refine Finset.sum_eq_zero fun p hp => ?_
    rw [mem_antidiag_iff] at hp
    rw [coeff_tateX_pow]
    change (if p.1 (Fin.last r) = 0 then f.coeff (initFinsupp p.1) else 0) *
      (if p.2 = Finsupp.single (Fin.last r) k then 1 else 0) = 0
    split_ifs with h1 h2
    · exfalso; apply hk
      have := congr_arg (fun a : Fin (r + 1) →₀ ℕ => a (Fin.last r)) hp
      simp [h1, h2] at this; exact this.symm
    · simp
    · simp
    · simp

/-- Polynomial Nagata shear `T_i ↦ T_i + s * T_last^{c^{i+1}}`, `T_last ↦ T_last`. -/
private noncomputable def shearPoly {K : Type u} [CommRing K] {r : ℕ} (c : ℕ) (s : K) :
    MvPolynomial (Fin (r + 1)) K →ₐ[K] MvPolynomial (Fin (r + 1)) K :=
  MvPolynomial.aeval (Fin.lastCases
    (MvPolynomial.X (Fin.last r))
    (fun i => MvPolynomial.X i.castSucc +
      MvPolynomial.C s * MvPolynomial.X (Fin.last r) ^ (c ^ (i.val + 1))))

private noncomputable def shearCoeff {K : Type u} [CommRing K] {r : ℕ} (c : ℕ) (s : K)
    (I J : Fin (r + 1) →₀ ℕ) : K :=
  MvPolynomial.coeff J (shearPoly c s (MvPolynomial.monomial I 1))

private theorem shearPoly_comp {K : Type u} [CommRing K] {r : ℕ} (c : ℕ) (s₁ s₂ : K) :
    (shearPoly (r := r) c s₁).comp (shearPoly c s₂) = shearPoly c (s₁ + s₂) := by
  apply MvPolynomial.algHom_ext
  intro j
  refine Fin.lastCases ?_ ?_ j
  · simp [shearPoly]
  · intro i
    simp only [AlgHom.comp_apply, shearPoly, MvPolynomial.aeval_X, Fin.lastCases_castSucc,
      map_add, map_mul, MvPolynomial.aeval_C, map_pow, Fin.lastCases_last]
    rw [← MvPolynomial.C_eq_algebraMap]
    ring

private theorem shearPoly_zero {K : Type u} [CommRing K] {r : ℕ} (c : ℕ) :
    shearPoly (K := K) (r := r) c 0 = AlgHom.id K _ := by
  apply MvPolynomial.algHom_ext
  intro j
  refine Fin.lastCases ?_ ?_ j <;> simp [shearPoly]

private theorem shearPoly_monomial_eq {K : Type u} [CommRing K] {r : ℕ} (c : ℕ) (s : K)
    (I : Fin (r + 1) →₀ ℕ) :
    shearPoly c s (MvPolynomial.monomial I 1) =
      ∑ J ∈ Fintype.piFinset (fun i : Fin r => Finset.range (I i.castSucc + 1)),
        MvPolynomial.monomial
          (snocFinsupp (Finsupp.equivFunOnFinite.symm J)
            (I (Fin.last r) + ∑ i : Fin r, (I i.castSucc - J i) * c ^ (i.val + 1)))
          ((∏ i : Fin r, ((I i.castSucc).choose (J i) : K)) *
            s ^ (∑ i : Fin r, (I i.castSucc - J i))) := by
  have hmon : MvPolynomial.monomial I (1 : K) =
      (∏ i : Fin r, MvPolynomial.X i.castSucc ^ (I i.castSucc)) *
        MvPolynomial.X (Fin.last r) ^ (I (Fin.last r)) := by
    rw [MvPolynomial.monomial_eq, map_one, one_mul, Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
      Fin.prod_univ_castSucc]
  rw [hmon, map_mul, map_prod, map_pow]
  have hlast : shearPoly c s (MvPolynomial.X (Fin.last r)) = MvPolynomial.X (Fin.last r) := by
    simp [shearPoly]
  rw [hlast]
  have hfac : ∀ i : Fin r,
      shearPoly c s (MvPolynomial.X i.castSucc ^ (I i.castSucc)) =
        ∑ k ∈ Finset.range (I i.castSucc + 1),
          MvPolynomial.monomial
            (Finsupp.single i.castSucc k +
              Finsupp.single (Fin.last r) ((I i.castSucc - k) * c ^ (i.val + 1)))
            (((I i.castSucc).choose k : K) * s ^ (I i.castSucc - k)) := by
    intro i
    rw [map_pow]
    have hXi : shearPoly c s (MvPolynomial.X i.castSucc) =
        MvPolynomial.X i.castSucc +
          MvPolynomial.C s * MvPolynomial.X (Fin.last r) ^ (c ^ (i.val + 1)) := by
      simp [shearPoly]
    rw [hXi, add_pow]
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [mul_pow, ← pow_mul, ← map_pow, MvPolynomial.monomial_add_single, MvPolynomial.monomial_eq,
      Finsupp.prod_single_index (h := fun n e => MvPolynomial.X n ^ e) (pow_zero _),
      map_mul, map_natCast, map_pow, mul_comm (c ^ (i.val + 1))]
    ring
  simp_rw [hfac]
  have hprod_sum :
      (∏ x : Fin r, ∑ k ∈ Finset.range (I x.castSucc + 1),
        MvPolynomial.monomial
          (Finsupp.single x.castSucc k +
            Finsupp.single (Fin.last r) ((I x.castSucc - k) * c ^ (x.val + 1)))
          (((I x.castSucc).choose k : K) * s ^ (I x.castSucc - k))) =
      ∑ J ∈ Fintype.piFinset (fun i : Fin r => Finset.range (I i.castSucc + 1)),
        ∏ x : Fin r,
          MvPolynomial.monomial
            (Finsupp.single x.castSucc (J x) +
              Finsupp.single (Fin.last r) ((I x.castSucc - J x) * c ^ (x.val + 1)))
            (((I x.castSucc).choose (J x) : K) * s ^ (I x.castSucc - J x)) := by
    rw [Finset.prod_sum]
    refine Finset.sum_bij (fun p _ i => p i (Finset.mem_univ i)) ?_ ?_ ?_ ?_
    · intro p hp
      rw [Fintype.mem_piFinset]
      intro i; exact Finset.mem_pi.mp hp i (Finset.mem_univ i)
    · intro p₁ _ p₂ _ h
      funext i _; exact congr_fun h i
    · intro J hJ
      exact ⟨fun i _ => J i, Finset.mem_pi.mpr fun i _ => Fintype.mem_piFinset.mp hJ i, rfl⟩
    · intro p _
      exact Finset.prod_attach Finset.univ (fun x =>
        MvPolynomial.monomial
          (Finsupp.single x.castSucc (p x (Finset.mem_univ x)) +
            Finsupp.single (Fin.last r)
              ((I x.castSucc - p x (Finset.mem_univ x)) * c ^ (x.val + 1)))
          (((I x.castSucc).choose (p x (Finset.mem_univ x)) : K) *
            s ^ (I x.castSucc - p x (Finset.mem_univ x))))
  rw [hprod_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun J hJ => ?_
  have hprod_mon : ∀ (t : Finset (Fin r)) (e : Fin r → Fin (r + 1) →₀ ℕ) (a : Fin r → K),
      ∏ x ∈ t, MvPolynomial.monomial (e x) (a x) =
        MvPolynomial.monomial (∑ x ∈ t, e x) (∏ x ∈ t, a x) := by
    intro t e a
    classical
    refine Finset.induction_on t ?_ ?_
    · simp [MvPolynomial.monomial_zero']
    · intro x s hx ihs
      rw [Finset.prod_insert hx, ihs, MvPolynomial.monomial_mul, Finset.sum_insert hx,
        Finset.prod_insert hx]
  rw [hprod_mon]
  have hXlast : MvPolynomial.X (Fin.last r) ^ (I (Fin.last r)) =
      MvPolynomial.monomial (Finsupp.single (Fin.last r) (I (Fin.last r))) (1 : K) := by
    rw [MvPolynomial.monomial_eq, map_one, one_mul,
      Finsupp.prod_single_index (h := fun n e => MvPolynomial.X n ^ e) (pow_zero _)]
  rw [hXlast, MvPolynomial.monomial_mul, mul_one, Finset.prod_mul_distrib,
    Finset.prod_pow_eq_pow_sum]
  refine congrArg (fun e => MvPolynomial.monomial e _) ?_
  ext j
  refine Fin.lastCases ?_ ?_ j
  · simp only [Finsupp.add_apply, Finsupp.finsetSum_apply, Finsupp.single_eq_same,
      snocFinsupp_last]
    have h0 : ∀ i : Fin r, (Finsupp.single i.castSucc (J i)) (Fin.last r) = 0 := fun i =>
      Finsupp.single_eq_of_ne (Fin.castSucc_lt_last i).ne.symm
    simp_rw [h0, zero_add]
    omega
  · intro i
    simp only [Finsupp.add_apply, Finsupp.finsetSum_apply, snocFinsupp]
    have hRHS : (Finsupp.equivFunOnFinite.symm
        (Fin.snoc (fun i => (Finsupp.equivFunOnFinite.symm J) i)
          (I (Fin.last r) + ∑ i, (I i.castSucc - J i) * c ^ (i.val + 1)))) i.castSucc = J i := by
      simp
    rw [hRHS]
    have hlast0 : (Finsupp.single (Fin.last r) (I (Fin.last r))) i.castSucc = 0 :=
      Finsupp.single_eq_of_ne (Fin.castSucc_lt_last i).ne
    rw [hlast0, add_zero, Finset.sum_eq_single i]
    · simp
    · intro i' _ hi'
      have h1 : (Finsupp.single i'.castSucc (J i')) i.castSucc = 0 :=
        Finsupp.single_eq_of_ne (fun heq => hi' (Fin.castSucc_inj.mp heq.symm))
      simp [h1]
    · intro hnot; exact absurd (Finset.mem_univ i) hnot

private theorem shearCoeff_eq {K : Type u} [CommRing K] {r : ℕ} (c : ℕ) (s : K)
    (I J : Fin (r + 1) →₀ ℕ) :
    shearCoeff c s I J =
      if (∀ i : Fin r, J i.castSucc ≤ I i.castSucc) ∧
          J (Fin.last r) =
            I (Fin.last r) + ∑ i : Fin r, (I i.castSucc - J i.castSucc) * c ^ (i.val + 1)
      then (∏ i : Fin r, ((I i.castSucc).choose (J i.castSucc) : K)) *
        s ^ (∑ i : Fin r, (I i.castSucc - J i.castSucc))
      else 0 := by
  unfold shearCoeff
  rw [shearPoly_monomial_eq, MvPolynomial.coeff_sum]
  simp_rw [MvPolynomial.coeff_monomial]
  split_ifs with hcond
  · rw [Finset.sum_eq_single (fun i : Fin r => J i.castSucc)]
    · rw [if_pos]
      ext j; refine Fin.lastCases ?_ ?_ j
      · simp [snocFinsupp_last, hcond.2]
      · intro i; simp [snocFinsupp]
    · intro f _ hne
      rw [if_neg]
      intro heq
      apply hne
      funext i
      have := congr_arg (fun a : Fin (r + 1) →₀ ℕ => a i.castSucc) heq
      simpa [snocFinsupp] using this
    · intro hnot
      exfalso; apply hnot
      rw [Fintype.mem_piFinset]
      intro i; exact Finset.mem_range.mpr (Nat.lt_succ_of_le (hcond.1 i))
  · refine Finset.sum_eq_zero fun f hf => ?_
    rw [if_neg]
    intro heq
    apply hcond
    rw [Fintype.mem_piFinset] at hf
    have hfi : ∀ i : Fin r, J i.castSucc = f i := fun i => by
      have := congr_arg (fun a : Fin (r + 1) →₀ ℕ => a i.castSucc) heq
      simpa [snocFinsupp] using this.symm
    refine ⟨fun i => by rw [hfi i]; exact Nat.lt_succ_iff.mp (Finset.mem_range.mp (hf i)), ?_⟩
    have hlast := congr_arg (fun a : Fin (r + 1) →₀ ℕ => a (Fin.last r)) heq
    simp only [snocFinsupp_last] at hlast
    rw [← hlast]
    congr 1; refine Finset.sum_congr rfl fun i _ => by rw [hfi i]

private theorem norm_shearCoeff_le_one {K : Type u} [NormedField K] [IsUltrametricDist K]
    {r : ℕ} (c : ℕ) (s : unitDiskSubring K) (I J : Fin (r + 1) →₀ ℕ) :
    ‖shearCoeff c (s : K) I J‖ ≤ 1 := by
  rw [shearCoeff_eq]
  split_ifs
  · rw [norm_mul, norm_prod, norm_pow]
    exact mul_le_one₀
      (Finset.prod_le_one (fun _ _ => norm_nonneg _) (fun i _ => norm_natCast_le_one _))
      (pow_nonneg (norm_nonneg _) _)
      (pow_le_one₀ (norm_nonneg _) s.2)
  · simp

private theorem shearCoeff_ne_zero_totalDeg_le {K : Type u} [CommRing K] {r : ℕ}
    {c : ℕ} (hc : 1 ≤ c) {s : K} {I J : Fin (r + 1) →₀ ℕ} (h : shearCoeff c s I J ≠ 0) :
    totalDeg I ≤ totalDeg J := by
  rw [shearCoeff_eq] at h
  have hcond : (∀ i : Fin r, J i.castSucc ≤ I i.castSucc) ∧
      J (Fin.last r) =
        I (Fin.last r) + ∑ i : Fin r, (I i.castSucc - J i.castSucc) * c ^ (i.val + 1) := by
    by_contra hc'; rw [if_neg hc'] at h; exact h rfl
  simp only [totalDeg, Fin.sum_univ_castSucc, hcond.2]
  have h1 : ∑ i : Fin r, (I i.castSucc - J i.castSucc) ≤
      ∑ i : Fin r, (I i.castSucc - J i.castSucc) * c ^ (i.val + 1) :=
    Finset.sum_le_sum fun i _ => Nat.le_mul_of_pos_right _ (pow_pos (by omega) _)
  have h2 : (∑ i : Fin r, J i.castSucc) + ∑ i : Fin r, (I i.castSucc - J i.castSucc) =
      ∑ i : Fin r, I i.castSucc := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => Nat.add_sub_of_le (hcond.1 i)
  omega

private theorem shearCoeff_ne_zero_bound_J {K : Type u} [CommRing K] {r : ℕ}
    {c : ℕ} (hc : 1 ≤ c) {s : K} {I J : Fin (r + 1) →₀ ℕ} (h : shearCoeff c s I J ≠ 0) :
    J ∈ boxDeg (r + 1) (totalDeg I * c ^ r) := by
  rw [shearCoeff_eq] at h
  have hcond : (∀ i : Fin r, J i.castSucc ≤ I i.castSucc) ∧
      J (Fin.last r) =
        I (Fin.last r) + ∑ i : Fin r, (I i.castSucc - J i.castSucc) * c ^ (i.val + 1) := by
    by_contra hc'; rw [if_neg hc'] at h; exact h rfl
  rw [mem_boxDeg_iff]
  intro j
  refine Fin.lastCases ?_ ?_ j
  · rw [hcond.2]
    have hsum : ∑ i : Fin r, (I i.castSucc - J i.castSucc) * c ^ (i.val + 1) ≤
        (∑ i : Fin r, I i.castSucc) * c ^ r := by
      rw [Finset.sum_mul]
      refine Finset.sum_le_sum fun i _ => ?_
      exact Nat.mul_le_mul (Nat.sub_le _ _) (Nat.pow_le_pow_right (by omega) i.isLt)
    have hlast_le : I (Fin.last r) ≤ I (Fin.last r) * c ^ r :=
      Nat.le_mul_of_pos_right _ (pow_pos (by omega) _)
    simp only [totalDeg, Fin.sum_univ_castSucc, add_mul]
    omega
  · intro i
    have h1 : J i.castSucc ≤ totalDeg I := (hcond.1 i).trans (apply_le_totalDeg I i.castSucc)
    exact h1.trans (Nat.le_mul_of_pos_right _ (pow_pos (by omega) _))

private noncomputable def shearMap {K : Type u} [NormedField K] [IsUltrametricDist K] {r : ℕ}
    (c : ℕ) (hc : 1 ≤ c) (s : unitDiskSubring K) :
    TateAlgebraO K (r + 1) →ₐ[unitDiskSubring K] TateAlgebraO K (r + 1) where
  toFun f :=
    { coeff := fun J => ∑ I ∈ boxDeg (r + 1) (totalDeg J), f.coeff I * shearCoeff c (s : K) I J
      norm_le_one := fun J =>
        IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one fun I _ => by
          rw [norm_mul]
          exact mul_le_one₀ (f.norm_le_one I) (norm_nonneg _) (norm_shearCoeff_le_one c s I J)
      tendsto_zero := by
        rw [Metric.tendsto_nhds]
        intro ε hε
        have hf := f.tendsto_zero.eventually (Iio_mem_nhds hε)
        rw [Filter.eventually_cofinite] at hf ⊢
        classical
        let Sf : Finset (Fin (r + 1) →₀ ℕ) := hf.toFinset
        let B : ℕ := Sf.sup (fun I => totalDeg I * c ^ r)
        refine (boxDeg (r + 1) B).finite_toSet.subset ?_
        intro J hJ
        have hJ' : ¬ ‖∑ I ∈ boxDeg (r + 1) (totalDeg J),
            f.coeff I * shearCoeff c (s : K) I J‖ < ε := by
          simpa [Real.dist_eq, abs_of_nonneg (norm_nonneg _)] using hJ
        by_contra hnot
        apply hJ'
        have hlt_all : ∀ I ∈ boxDeg (r + 1) (totalDeg J),
            ‖f.coeff I * shearCoeff c (s : K) I J‖ < ε := by
          intro I _
          by_cases hsc : shearCoeff c (s : K) I J = 0
          · rw [hsc, mul_zero, norm_zero]; exact hε
          · have hInot : I ∉ Sf := by
              intro hISf
              apply hnot
              have hJb := shearCoeff_ne_zero_bound_J hc hsc
              rw [Finset.mem_coe, mem_boxDeg_iff]
              rw [mem_boxDeg_iff] at hJb
              intro j
              exact (hJb j).trans (Finset.le_sup (f := fun I => totalDeg I * c ^ r) hISf)
            have hIlt : ‖f.coeff I‖ < ε := by simpa [Sf] using hInot
            rw [norm_mul]
            exact (mul_le_of_le_one_right (norm_nonneg _) (norm_shearCoeff_le_one c s I J)).trans_lt
              hIlt
        by_cases hne : (boxDeg (r + 1) (totalDeg J)).Nonempty
        · obtain ⟨I₁, hI₁, hmax⟩ := Finset.exists_max_image _
            (fun I => ‖f.coeff I * shearCoeff c (s : K) I J‖) hne
          exact (IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (norm_nonneg _) hmax).trans_lt
            (hlt_all I₁ hI₁)
        · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.sum_empty, norm_zero]; exact hε }
  map_one' := tate_ext fun J => by
    change ∑ I ∈ boxDeg (r + 1) (totalDeg J),
        (if I = 0 then (1 : K) else 0) * shearCoeff c (s : K) I J = if J = 0 then 1 else 0
    rw [Finset.sum_eq_single (0 : Fin (r + 1) →₀ ℕ)]
    · rw [if_pos rfl, one_mul]
      simp only [shearCoeff, MvPolynomial.monomial_zero', map_one, MvPolynomial.coeff_one]
      by_cases hJ : J = 0 <;> simp [hJ, eq_comm]
    · intro I _ hI; simp [hI]
    · intro hnot; exact absurd (mem_boxDeg_of_totalDeg_le (by simp [totalDeg_zero])) hnot
  map_mul' f g := tate_ext fun J => by
    change ∑ I ∈ boxDeg (r + 1) (totalDeg J), (f * g).coeff I * shearCoeff c (s : K) I J =
      ∑ p ∈ Finset.HasAntidiagonal.antidiagonal J,
        (∑ I₁ ∈ boxDeg (r + 1) (totalDeg p.1), f.coeff I₁ * shearCoeff c (s : K) I₁ p.1) *
        (∑ I₂ ∈ boxDeg (r + 1) (totalDeg p.2), g.coeff I₂ * shearCoeff c (s : K) I₂ p.2)
    let B := boxDeg (r + 1) (totalDeg J)
    let B2 := boxDeg (r + 1) (2 * totalDeg J)
    have hbox_sub : ∀ {M : ℕ}, M ≤ totalDeg J → boxDeg (r + 1) M ⊆ B := fun hM I hI =>
      mem_boxDeg_iff.mpr fun j => (mem_boxDeg_iff.mp hI j).trans hM
    have hcoeff_mul_sc : ∀ I₁ I₂ : Fin (r + 1) →₀ ℕ,
        shearCoeff c (s : K) (I₁ + I₂) J =
          ∑ p ∈ Finset.HasAntidiagonal.antidiagonal J,
            shearCoeff c (s : K) I₁ p.1 * shearCoeff c (s : K) I₂ p.2 := by
      intro I₁ I₂
      unfold shearCoeff
      have hm : MvPolynomial.monomial (I₁ + I₂) (1 : K) =
          MvPolynomial.monomial I₁ 1 * MvPolynomial.monomial I₂ 1 := by
        rw [MvPolynomial.monomial_mul, mul_one]
      rw [hm, map_mul, MvPolynomial.coeff_mul]
    have hLHS : ∑ I ∈ B, (f * g).coeff I * shearCoeff c (s : K) I J =
        ∑ q ∈ B ×ˢ B, f.coeff q.1 * g.coeff q.2 * shearCoeff c (s : K) (q.1 + q.2) J := by
      have hBsub : B ⊆ B2 := fun I hI =>
        mem_boxDeg_iff.mpr fun j => (mem_boxDeg_iff.mp hI j).trans (by omega)
      rw [Finset.sum_subset hBsub (fun I _ hInot => by
        have hsc0 : shearCoeff c (s : K) I J = 0 := by
          by_contra hne
          exact hInot (mem_boxDeg_of_totalDeg_le (shearCoeff_ne_zero_totalDeg_le hc hne))
        simp [hsc0])]
      rw [← Finset.sum_fiberwise_of_maps_to (s := B ×ˢ B) (t := B2)
        (g := fun q : (Fin (r + 1) →₀ ℕ) × (Fin (r + 1) →₀ ℕ) => q.1 + q.2)
        (fun q hq => by
          rw [Finset.mem_product] at hq
          exact mem_boxDeg_iff.mpr fun j => by
            have h1 := mem_boxDeg_iff.mp hq.1 j
            have h2 := mem_boxDeg_iff.mp hq.2 j
            simp only [Finsupp.add_apply]; omega)]
      refine Finset.sum_congr rfl fun I _ => ?_
      by_cases hsc : shearCoeff c (s : K) I J = 0
      · rw [hsc, mul_zero]; symm
        refine Finset.sum_eq_zero fun q hq => ?_
        rw [(Finset.mem_filter.mp hq).2, hsc, mul_zero]
      · have hIB : I ∈ B := mem_boxDeg_of_totalDeg_le (shearCoeff_ne_zero_totalDeg_le hc hsc)
        rw [tate_coeff_mul, Finset.sum_mul]
        refine Finset.sum_congr ?_ fun q hq => by rw [(Finset.mem_filter.mp hq).2]
        ext q
        simp only [mem_antidiag_iff, Finset.mem_filter, Finset.mem_product]
        refine ⟨fun hq => ⟨⟨?_, ?_⟩, hq⟩, fun h => h.2⟩
        · exact mem_boxDeg_iff.mpr fun j => by
            have h1 := mem_boxDeg_iff.mp hIB j
            have h2 := congr_arg (fun a : Fin (r + 1) →₀ ℕ => a j) hq
            simp only [Finsupp.add_apply] at h2; omega
        · exact mem_boxDeg_iff.mpr fun j => by
            have h1 := mem_boxDeg_iff.mp hIB j
            have h2 := congr_arg (fun a : Fin (r + 1) →₀ ℕ => a j) hq
            simp only [Finsupp.add_apply] at h2; omega
    have hRHS : ∑ p ∈ Finset.HasAntidiagonal.antidiagonal J,
        (∑ I₁ ∈ boxDeg (r + 1) (totalDeg p.1), f.coeff I₁ * shearCoeff c (s : K) I₁ p.1) *
        (∑ I₂ ∈ boxDeg (r + 1) (totalDeg p.2), g.coeff I₂ * shearCoeff c (s : K) I₂ p.2) =
        ∑ q ∈ B ×ˢ B, f.coeff q.1 * g.coeff q.2 * shearCoeff c (s : K) (q.1 + q.2) J := by
      have h1 : ∀ p ∈ Finset.HasAntidiagonal.antidiagonal J,
          (∑ I₁ ∈ boxDeg (r + 1) (totalDeg p.1), f.coeff I₁ * shearCoeff c (s : K) I₁ p.1) *
          (∑ I₂ ∈ boxDeg (r + 1) (totalDeg p.2), g.coeff I₂ * shearCoeff c (s : K) I₂ p.2) =
          (∑ I₁ ∈ B, f.coeff I₁ * shearCoeff c (s : K) I₁ p.1) *
          (∑ I₂ ∈ B, g.coeff I₂ * shearCoeff c (s : K) I₂ p.2) := by
        intro p hp
        rw [mem_antidiag_iff] at hp
        have htd : totalDeg p.1 + totalDeg p.2 = totalDeg J := by
          rw [← hp]; simp only [totalDeg, Finsupp.add_apply, Finset.sum_add_distrib]
        congr 1
        · exact Finset.sum_subset (hbox_sub (by omega)) fun I _ hnot => by
            have hsc0 : shearCoeff c (s : K) I p.1 = 0 := by
              by_contra hne
              exact hnot (mem_boxDeg_of_totalDeg_le (shearCoeff_ne_zero_totalDeg_le hc hne))
            simp [hsc0]
        · exact Finset.sum_subset (hbox_sub (by omega)) fun I _ hnot => by
            have hsc0 : shearCoeff c (s : K) I p.2 = 0 := by
              by_contra hne
              exact hnot (mem_boxDeg_of_totalDeg_le (shearCoeff_ne_zero_totalDeg_le hc hne))
            simp [hsc0]
      rw [Finset.sum_congr rfl h1]
      have hprod_in : ∀ p ∈ Finset.HasAntidiagonal.antidiagonal J,
          (∑ I₁ ∈ B, f.coeff I₁ * shearCoeff c (s : K) I₁ p.1) *
          (∑ I₂ ∈ B, g.coeff I₂ * shearCoeff c (s : K) I₂ p.2) =
          ∑ q ∈ B ×ˢ B,
            (f.coeff q.1 * shearCoeff c (s : K) q.1 p.1) *
            (g.coeff q.2 * shearCoeff c (s : K) q.2 p.2) := fun p _ => by
        rw [Finset.sum_mul_sum, ← Finset.sum_product']
      rw [Finset.sum_congr rfl hprod_in, Finset.sum_comm]
      refine Finset.sum_congr rfl fun q _ => ?_
      rw [hcoeff_mul_sc, Finset.mul_sum]
      refine Finset.sum_congr rfl fun p _ => by ring
    rw [hLHS, hRHS]
  map_zero' := tate_ext fun J => by simp [tate_coeff_zero]
  map_add' f g := tate_ext fun J => by
    change ∑ I ∈ boxDeg (r + 1) (totalDeg J),
        (f.coeff I + g.coeff I) * shearCoeff c (s : K) I J = _
    simp_rw [add_mul, Finset.sum_add_distrib]; rfl
  commutes' a := tate_ext fun J => by
    change ∑ I ∈ boxDeg (r + 1) (totalDeg J),
        (if I = 0 then (a : K) else 0) * shearCoeff c (s : K) I J = if J = 0 then (a : K) else 0
    rw [Finset.sum_eq_single (0 : Fin (r + 1) →₀ ℕ)]
    · rw [if_pos rfl]
      simp only [shearCoeff, MvPolynomial.monomial_zero', map_one, MvPolynomial.coeff_one]
      by_cases hJ : J = 0 <;> simp [hJ, eq_comm]
    · intro I _ hI; simp [hI]
    · intro hnot; exact absurd (mem_boxDeg_of_totalDeg_le (by simp [totalDeg_zero])) hnot

private theorem shearMap_comp {K : Type u} [NormedField K] [IsUltrametricDist K] {r : ℕ}
    (c : ℕ) (hc : 1 ≤ c) (s₁ s₂ : unitDiskSubring K) :
    (shearMap (K := K) (r := r) c hc s₁).comp (shearMap c hc s₂) =
      shearMap c hc (s₁ + s₂) := by
  refine AlgHom.ext fun f => tate_ext fun J => ?_
  change ∑ L ∈ boxDeg (r + 1) (totalDeg J),
      (∑ I ∈ boxDeg (r + 1) (totalDeg L), f.coeff I * shearCoeff c (s₂ : K) I L) *
        shearCoeff c (s₁ : K) L J =
    ∑ I ∈ boxDeg (r + 1) (totalDeg J),
      f.coeff I * shearCoeff c ((s₁ + s₂ : unitDiskSubring K) : K) I J
  let B := boxDeg (r + 1) (totalDeg J)
  have h1 : ∀ L ∈ B,
      (∑ I ∈ boxDeg (r + 1) (totalDeg L), f.coeff I * shearCoeff c (s₂ : K) I L) *
        shearCoeff c (s₁ : K) L J =
      (∑ I ∈ B, f.coeff I * shearCoeff c (s₂ : K) I L) * shearCoeff c (s₁ : K) L J := by
    intro L _
    by_cases hsc1 : shearCoeff c (s₁ : K) L J = 0
    · simp [hsc1]
    · congr 1
      have hsub : boxDeg (r + 1) (totalDeg L) ⊆ B := fun I hI =>
        mem_boxDeg_iff.mpr fun j =>
          (mem_boxDeg_iff.mp hI j).trans (shearCoeff_ne_zero_totalDeg_le hc hsc1)
      exact Finset.sum_subset hsub fun I _ hnot => by
        have hsc2 : shearCoeff c (s₂ : K) I L = 0 := by
          by_contra hne
          exact hnot (mem_boxDeg_of_totalDeg_le (shearCoeff_ne_zero_totalDeg_le hc hne))
        simp [hsc2]
  rw [Finset.sum_congr rfl h1]
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun I _ => ?_
  have hsc_comp : ∑ L ∈ B, shearCoeff c (s₂ : K) I L * shearCoeff c (s₁ : K) L J =
      shearCoeff c ((s₁ : K) + (s₂ : K)) I J := by
    have hpoly : shearPoly c (s₁ : K) (shearPoly c (s₂ : K) (MvPolynomial.monomial I 1)) =
        shearPoly c ((s₁ : K) + (s₂ : K)) (MvPolynomial.monomial I 1) := by
      have := AlgHom.congr_fun (shearPoly_comp (K := K) (r := r) c (s₁ : K) (s₂ : K))
        (MvPolynomial.monomial I 1)
      simpa [AlgHom.comp_apply] using this
    have hcJ := congr_arg (MvPolynomial.coeff J) hpoly
    change MvPolynomial.coeff J (shearPoly c (s₁ : K) (shearPoly c (s₂ : K)
      (MvPolynomial.monomial I 1))) = shearCoeff c ((s₁ : K) + (s₂ : K)) I J at hcJ
    rw [← hcJ]
    set p := shearPoly c (s₂ : K) (MvPolynomial.monomial I 1)
    conv_rhs => rw [p.as_sum]
    rw [map_sum, MvPolynomial.coeff_sum]
    have hterm : ∀ L, MvPolynomial.coeff J (shearPoly c (s₁ : K)
        (MvPolynomial.monomial L (MvPolynomial.coeff L p))) =
        shearCoeff c (s₂ : K) I L * shearCoeff c (s₁ : K) L J := fun L => by
      have hm : MvPolynomial.monomial L (MvPolynomial.coeff L p) =
          MvPolynomial.C (MvPolynomial.coeff L p) * MvPolynomial.monomial L 1 := by
        rw [MvPolynomial.C_mul_monomial, mul_one]
      rw [hm, map_mul, shearPoly, MvPolynomial.aeval_C, ← MvPolynomial.C_eq_algebraMap,
        MvPolynomial.coeff_C_mul]
      rfl
    simp_rw [hterm]
    classical
    have hsu1 : ∑ L ∈ B, shearCoeff c (s₂ : K) I L * shearCoeff c (s₁ : K) L J =
        ∑ L ∈ B ∪ p.support, shearCoeff c (s₂ : K) I L * shearCoeff c (s₁ : K) L J := by
      refine Finset.sum_subset Finset.subset_union_left fun L _ hLnot => ?_
      have hsc1 : shearCoeff c (s₁ : K) L J = 0 := by
        by_contra hne
        exact hLnot (mem_boxDeg_of_totalDeg_le (shearCoeff_ne_zero_totalDeg_le hc hne))
      simp [hsc1]
    have hsu2 : ∑ L ∈ p.support, shearCoeff c (s₂ : K) I L * shearCoeff c (s₁ : K) L J =
        ∑ L ∈ B ∪ p.support, shearCoeff c (s₂ : K) I L * shearCoeff c (s₁ : K) L J := by
      refine Finset.sum_subset Finset.subset_union_right fun L _ hLnot => ?_
      have h0 : MvPolynomial.coeff L p = 0 := MvPolynomial.notMem_support_iff.mp hLnot
      change MvPolynomial.coeff L p * _ = 0
      simp [h0]
    rw [hsu1, ← hsu2]
  have hmul : ∑ L ∈ B, f.coeff I * shearCoeff c (s₂ : K) I L * shearCoeff c (s₁ : K) L J =
      f.coeff I * ∑ L ∈ B, shearCoeff c (s₂ : K) I L * shearCoeff c (s₁ : K) L J := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun L _ => by ring
  rw [hmul, hsc_comp]
  rfl

private theorem shearMap_zero {K : Type u} [NormedField K] [IsUltrametricDist K] {r : ℕ}
    (c : ℕ) (hc : 1 ≤ c) :
    shearMap (K := K) (r := r) c hc 0 = AlgHom.id (unitDiskSubring K) _ := by
  refine AlgHom.ext fun f => tate_ext fun J => ?_
  change ∑ I ∈ boxDeg (r + 1) (totalDeg J), f.coeff I * shearCoeff c (0 : K) I J = f.coeff J
  have hsc0 : ∀ I, shearCoeff c (0 : K) I J = if I = J then 1 else 0 := fun I => by
    unfold shearCoeff
    rw [shearPoly_zero, AlgHom.id_apply, MvPolynomial.coeff_monomial]
  simp_rw [hsc0]
  rw [Finset.sum_eq_single J]
  · simp
  · intro I _ hI; simp [hI]
  · intro hnot; exact absurd (mem_boxDeg_of_totalDeg_le le_rfl) hnot

private noncomputable def shearEquiv {K : Type u} [NormedField K] [IsUltrametricDist K] {r : ℕ}
    (c : ℕ) (hc : 1 ≤ c) (s : unitDiskSubring K) :
    TateAlgebraO K (r + 1) ≃ₐ[unitDiskSubring K] TateAlgebraO K (r + 1) :=
  AlgEquiv.ofAlgHom (shearMap c hc s) (shearMap c hc (-s))
    (by rw [shearMap_comp, add_neg_cancel, shearMap_zero])
    (by rw [shearMap_comp, neg_add_cancel, shearMap_zero])

private theorem residueMk_shearCoeff {K : Type u} [NormedField K] [IsUltrametricDist K] {r : ℕ}
    (c : ℕ) (s : unitDiskSubring K) (I J : Fin (r + 1) →₀ ℕ) :
    residueMk K ⟨shearCoeff c (s : K) I J, norm_shearCoeff_le_one c s I J⟩ =
      shearCoeff c (residueMk K s) I J := by
  simp only [shearCoeff_eq]
  split_ifs
  · have hsub : (⟨(∏ i : Fin r, ((I i.castSucc).choose (J i.castSucc) : K)) *
        (s : K) ^ (∑ i : Fin r, (I i.castSucc - J i.castSucc)),
        by
          show ‖(∏ i : Fin r, ((I i.castSucc).choose (J i.castSucc) : K)) *
            (s : K) ^ (∑ i : Fin r, (I i.castSucc - J i.castSucc))‖ ≤ 1
          rw [norm_mul, norm_prod, norm_pow]
          exact mul_le_one₀
            (Finset.prod_le_one (fun _ _ => norm_nonneg _) (fun _ _ => norm_natCast_le_one _))
            (pow_nonneg (norm_nonneg _) _) (pow_le_one₀ (norm_nonneg _) s.2)⟩ :
        unitDiskSubring K) =
        (∏ i : Fin r, ((I i.castSucc).choose (J i.castSucc) : unitDiskSubring K)) *
          s ^ (∑ i : Fin r, (I i.castSucc - J i.castSucc)) := by
      apply Subtype.ext; simp
    rw [hsub, map_mul, map_prod, map_pow]
    simp only [map_natCast]
  · change residueMk K 0 = 0
    exact map_zero _

private theorem tateRed_shearMap {K : Type u} [NormedField K] [IsUltrametricDist K] {r : ℕ}
    (c : ℕ) (hc : 1 ≤ c) (s : unitDiskSubring K) (f : TateAlgebraO K (r + 1)) :
    tateRed (shearMap c hc s f) = shearPoly c (residueMk K s) (tateRed f) := by
  apply MvPolynomial.ext
  intro J
  rw [coeff_tateRed]
  have hsum : (⟨(shearMap c hc s f).coeff J, (shearMap c hc s f).norm_le_one J⟩ :
      unitDiskSubring K) =
      ∑ I ∈ boxDeg (r + 1) (totalDeg J),
        (⟨f.coeff I, f.norm_le_one I⟩ : unitDiskSubring K) *
        ⟨shearCoeff c (s : K) I J, norm_shearCoeff_le_one c s I J⟩ := by
    apply Subtype.ext
    change ∑ I ∈ boxDeg (r + 1) (totalDeg J), f.coeff I * shearCoeff c (s : K) I J = _
    simp
  rw [hsum, map_sum]
  simp_rw [map_mul, residueMk_shearCoeff, ← coeff_tateRed]
  set p := tateRed f
  conv_rhs => rw [p.as_sum]
  rw [map_sum, MvPolynomial.coeff_sum]
  have hterm : ∀ I, MvPolynomial.coeff J (shearPoly c (residueMk K s)
      (MvPolynomial.monomial I (MvPolynomial.coeff I p))) =
      MvPolynomial.coeff I p * shearCoeff c (residueMk K s) I J := fun I => by
    have hm : MvPolynomial.monomial I (MvPolynomial.coeff I p) =
        MvPolynomial.C (MvPolynomial.coeff I p) * MvPolynomial.monomial I 1 := by
      rw [MvPolynomial.C_mul_monomial, mul_one]
    rw [hm, map_mul, shearPoly, MvPolynomial.aeval_C, ← MvPolynomial.C_eq_algebraMap,
      MvPolynomial.coeff_C_mul]
    rfl
  simp_rw [hterm]
  classical
  let B := boxDeg (r + 1) (totalDeg J)
  have h1 : ∑ I ∈ B, MvPolynomial.coeff I p * shearCoeff c (residueMk K s) I J =
      ∑ I ∈ B ∪ p.support, MvPolynomial.coeff I p * shearCoeff c (residueMk K s) I J := by
    refine Finset.sum_subset Finset.subset_union_left fun I _ hnot => ?_
    have hsc0 : shearCoeff c (residueMk K s) I J = 0 := by
      by_contra hne
      exact hnot (mem_boxDeg_of_totalDeg_le (shearCoeff_ne_zero_totalDeg_le hc hne))
    simp [hsc0]
  have h2 : ∑ I ∈ p.support, MvPolynomial.coeff I p * shearCoeff c (residueMk K s) I J =
      ∑ I ∈ B ∪ p.support, MvPolynomial.coeff I p * shearCoeff c (residueMk K s) I J := by
    refine Finset.sum_subset Finset.subset_union_right fun I _ hnot => ?_
    simp [MvPolynomial.notMem_support_iff.mp hnot]
  rw [h1, ← h2]

private def nagataWeight {r : ℕ} (c : ℕ) (I : Fin (r + 1) →₀ ℕ) : ℕ :=
  I (Fin.last r) + ∑ i : Fin r, I i.castSucc * c ^ (i.val + 1)

private theorem nagataWeight_inj {r c : ℕ} {I₁ I₂ : Fin (r + 1) →₀ ℕ}
    (h1 : ∀ j, I₁ j < c) (h2 : ∀ j, I₂ j < c)
    (heq : nagataWeight c I₁ = nagataWeight c I₂) : I₁ = I₂ := by
  have hc : 0 < c := lt_of_le_of_lt (Nat.zero_le _) (h1 (Fin.last r))
  have hdigits : ∀ (k : ℕ) (a b : Fin k → ℕ),
      (∀ i, a i < c) → (∀ i, b i < c) →
      (∑ i : Fin k, a i * c ^ i.val = ∑ i : Fin k, b i * c ^ i.val) → a = b := by
    intro k
    induction k with
    | zero => intro a b _ _ _; funext i; exact Fin.elim0 i
    | succ m ih =>
      intro a b ha hb hsum
      have hsplit : ∀ (f : Fin (m + 1) → ℕ),
          ∑ i : Fin (m + 1), f i * c ^ i.val =
            f 0 + c * ∑ i : Fin m, f i.succ * c ^ i.val := fun f => by
        rw [Fin.sum_univ_succ, Fin.val_zero, pow_zero, mul_one, Finset.mul_sum]
        congr 1
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Fin.val_succ, pow_succ]; ring
      rw [hsplit a, hsplit b] at hsum
      have hmod : a 0 = b 0 := by
        have hm := congr_arg (· % c) hsum
        rw [Nat.add_mul_mod_self_left, Nat.add_mul_mod_self_left,
          Nat.mod_eq_of_lt (ha 0), Nat.mod_eq_of_lt (hb 0)] at hm
        exact hm
      have htail : ∑ i : Fin m, a i.succ * c ^ i.val = ∑ i : Fin m, b i.succ * c ^ i.val := by
        have hmul : c * ∑ i : Fin m, a i.succ * c ^ i.val =
            c * ∑ i : Fin m, b i.succ * c ^ i.val := by omega
        exact Nat.eq_of_mul_eq_mul_left hc hmul
      have hsucc := ih (fun i => a i.succ) (fun i => b i.succ)
        (fun i => ha i.succ) (fun i => hb i.succ) htail
      funext i
      refine Fin.cases hmod (fun j => congr_fun hsucc j) i
  let f₁ : Fin (r + 1) → ℕ := Fin.cases (I₁ (Fin.last r)) (fun i => I₁ i.castSucc)
  let f₂ : Fin (r + 1) → ℕ := Fin.cases (I₂ (Fin.last r)) (fun i => I₂ i.castSucc)
  have hf : ∀ (I : Fin (r + 1) →₀ ℕ),
      ∑ j : Fin (r + 1), Fin.cases (I (Fin.last r)) (fun i => I i.castSucc) j * c ^ j.val =
        nagataWeight c I := fun I => by
    rw [Fin.sum_univ_succ, Fin.val_zero, pow_zero, mul_one, Fin.cases_zero]
    simp [nagataWeight, Fin.cases_succ]
  have heq' := hdigits (r + 1) f₁ f₂
    (fun j => Fin.cases (h1 (Fin.last r)) (fun i => h1 i.castSucc) j)
    (fun j => Fin.cases (h2 (Fin.last r)) (fun i => h2 i.castSucc) j)
    (by rw [hf I₁, hf I₂]; exact heq)
  ext j
  refine Fin.lastCases ?_ ?_ j
  · simpa [f₁, f₂] using congr_fun heq' 0
  · intro i; simpa [f₁, f₂] using congr_fun heq' i.succ

private def IsDistinguished {K : Type u} [NormedField K] [IsUltrametricDist K] {r : ℕ}
    (g : TateAlgebraO K (r + 1)) (s : ℕ) (ρ : ℝ) : Prop :=
  0 ≤ ρ ∧ ρ < 1 ∧ g.coeff (Finsupp.single (Fin.last r) s) = 1 ∧
  ∀ J : Fin (r + 1) →₀ ℕ,
    (s < J (Fin.last r) ∨ (J (Fin.last r) = s ∧ J ≠ Finsupp.single (Fin.last r) s)) →
    ‖g.coeff J‖ ≤ ρ

private theorem exists_distinguished_poly {k : Type u} [CommRing k] {r : ℕ}
    (p : MvPolynomial (Fin (r + 1)) k) (hp : p ≠ 0) :
    ∃ (c s : ℕ), 1 ≤ c ∧
      MvPolynomial.coeff (Finsupp.single (Fin.last r) s) (shearPoly c (1 : k) p) ≠ 0 ∧
      ∀ J : Fin (r + 1) →₀ ℕ,
        (s < J (Fin.last r) ∨ (J (Fin.last r) = s ∧ J ≠ Finsupp.single (Fin.last r) s)) →
        MvPolynomial.coeff J (shearPoly c (1 : k) p) = 0 := by
  classical
  have hne : p.support.Nonempty := MvPolynomial.support_nonempty.mpr hp
  let c : ℕ := p.support.sup totalDeg + 2
  have hc : 1 ≤ c := by omega
  have hlt_c : ∀ I ∈ p.support, ∀ j : Fin (r + 1), I j < c := fun I hI j => by
    have h1 : I j ≤ totalDeg I := apply_le_totalDeg I j
    have h2 : totalDeg I ≤ p.support.sup totalDeg := Finset.le_sup (f := totalDeg) hI
    omega
  obtain ⟨Istar, hIstar, hmax⟩ := Finset.exists_max_image p.support (nagataWeight c) hne
  let s : ℕ := nagataWeight c Istar
  refine ⟨c, s, hc, ?_, ?_⟩
  · have hcoeff : ∀ J, MvPolynomial.coeff J (shearPoly c (1 : k) p) =
        ∑ I ∈ p.support, MvPolynomial.coeff I p * shearCoeff c (1 : k) I J := fun J => by
      conv_lhs => rw [p.as_sum]
      rw [map_sum, MvPolynomial.coeff_sum]
      refine Finset.sum_congr rfl fun I _ => ?_
      have hm : MvPolynomial.monomial I (MvPolynomial.coeff I p) =
          MvPolynomial.C (MvPolynomial.coeff I p) * MvPolynomial.monomial I 1 := by
        rw [MvPolynomial.C_mul_monomial, mul_one]
      rw [hm, map_mul, shearPoly, MvPolynomial.aeval_C, ← MvPolynomial.C_eq_algebraMap,
        MvPolynomial.coeff_C_mul]
      rfl
    rw [hcoeff, Finset.sum_eq_single Istar]
    · have hsc1 : shearCoeff c (1 : k) Istar (Finsupp.single (Fin.last r) s) = 1 := by
        rw [shearCoeff_eq, if_pos]
        · simp [Fin.castSucc_ne_last]
        · refine ⟨fun i => by simp [Fin.castSucc_ne_last], ?_⟩
          simp [s, nagataWeight, Fin.castSucc_ne_last]
      rw [hsc1, mul_one]
      exact MvPolynomial.mem_support_iff.mp hIstar
    · intro I hI hIne
      have hsc0 : shearCoeff c (1 : k) I (Finsupp.single (Fin.last r) s) = 0 := by
        rw [shearCoeff_eq, if_neg]
        rintro ⟨_, hlast⟩
        have hw : nagataWeight c I = s := by
          simpa [nagataWeight, Fin.castSucc_ne_last] using hlast.symm
        exact hIne (nagataWeight_inj (hlt_c I hI) (hlt_c Istar hIstar) hw)
      simp [hsc0]
    · intro hnot; exact absurd hIstar hnot
  · intro J hJ
    conv_lhs => rw [p.as_sum]
    rw [map_sum, MvPolynomial.coeff_sum]
    refine Finset.sum_eq_zero fun I hI => ?_
    have hm : MvPolynomial.monomial I (MvPolynomial.coeff I p) =
        MvPolynomial.C (MvPolynomial.coeff I p) * MvPolynomial.monomial I 1 := by
      rw [MvPolynomial.C_mul_monomial, mul_one]
    rw [hm, map_mul, shearPoly, MvPolynomial.aeval_C, ← MvPolynomial.C_eq_algebraMap,
      MvPolynomial.coeff_C_mul]
    change MvPolynomial.coeff I p * shearCoeff c (1 : k) I J = 0
    have hsc0 : shearCoeff c (1 : k) I J = 0 := by
      rw [shearCoeff_eq, if_neg]
      rintro ⟨hle, hlast⟩
      have hle_w : J (Fin.last r) ≤ nagataWeight c I := by
        rw [hlast]; unfold nagataWeight
        gcongr with i _
        exact Nat.sub_le _ _
      have hw_le : nagataWeight c I ≤ s := hmax I hI
      rcases hJ with hgt | ⟨heq_s, hJne⟩
      · omega
      · have hw_eq : nagataWeight c I = s := by omega
        have hIeq : I = Istar := nagataWeight_inj (hlt_c I hI) (hlt_c Istar hIstar) hw_eq
        have hsum_eq : ∑ i : Fin r, (I i.castSucc - J i.castSucc) * c ^ (i.val + 1) =
            ∑ i : Fin r, I i.castSucc * c ^ (i.val + 1) := by
          have : I (Fin.last r) + ∑ i : Fin r, (I i.castSucc - J i.castSucc) * c ^ (i.val + 1) =
              I (Fin.last r) + ∑ i : Fin r, I i.castSucc * c ^ (i.val + 1) := by
            rw [← hlast, heq_s, ← hw_eq]; rfl
          omega
        have hJi0 : ∀ i : Fin r, J i.castSucc = 0 := by
          intro i
          by_contra hpos
          have hlt_term : (I i.castSucc - J i.castSucc) * c ^ (i.val + 1) <
              I i.castSucc * c ^ (i.val + 1) := by
            have hle_i := hle i
            have hsub_lt : I i.castSucc - J i.castSucc < I i.castSucc := by omega
            exact Nat.mul_lt_mul_of_pos_right hsub_lt (pow_pos (by omega) _)
          have hsum_lt : ∑ j : Fin r, (I j.castSucc - J j.castSucc) * c ^ (j.val + 1) <
              ∑ j : Fin r, I j.castSucc * c ^ (j.val + 1) :=
            Finset.sum_lt_sum (fun j _ => Nat.mul_le_mul_right _ (Nat.sub_le _ _))
              ⟨i, Finset.mem_univ i, hlt_term⟩
          omega
        apply hJne
        ext j; refine Fin.lastCases ?_ ?_ j
        · simp [heq_s]
        · intro i; simp [hJi0 i, Fin.castSucc_ne_last]
    simp [hsc0]

private theorem exists_distinguished {K : Type u} [NormedField K] [IsUltrametricDist K] {r : ℕ}
    (g : TateAlgebraO K (r + 1)) (hg : tateRed g ≠ 0) :
    ∃ (c s : ℕ) (hc : 1 ≤ c) (ρ : ℝ) (u : unitDiskSubring K),
      ‖(u : K)‖ = 1 ∧
      IsDistinguished (algebraMap (unitDiskSubring K) (TateAlgebraO K (r + 1)) u *
        shearMap c hc 1 g) s ρ := by
  obtain ⟨c, s, hc, hne, hzero⟩ := exists_distinguished_poly (tateRed g) hg
  set g1 := shearMap c hc 1 g
  have hred1 : tateRed g1 = shearPoly c (1 : ResidueField K) (tateRed g) := by
    have := tateRed_shearMap c hc 1 g
    simpa [map_one] using this
  have hnorm1 : ‖g1.coeff (Finsupp.single (Fin.last r) s)‖ = 1 := by
    have hcoeff_ne : residueMk K
        ⟨g1.coeff (Finsupp.single (Fin.last r) s), g1.norm_le_one _⟩ ≠ 0 := by
      rw [← coeff_tateRed, hred1]; exact hne
    have hnot_lt : ¬ ‖g1.coeff (Finsupp.single (Fin.last r) s)‖ < 1 := by
      intro hlt; exact hcoeff_ne ((residueMk_eq_zero_iff _).mpr hlt)
    exact le_antisymm (g1.norm_le_one _) (not_lt.mp hnot_lt)
  have hcoeff1_ne : g1.coeff (Finsupp.single (Fin.last r) s) ≠ 0 := by
    intro h0; rw [h0, norm_zero] at hnorm1; norm_num at hnorm1
  let u : unitDiskSubring K :=
    ⟨(g1.coeff (Finsupp.single (Fin.last r) s))⁻¹,
      by show ‖(g1.coeff (Finsupp.single (Fin.last r) s))⁻¹‖ ≤ 1; rw [norm_inv, hnorm1, inv_one]⟩
  have hu_norm : ‖(u : K)‖ = 1 := by simp [u, norm_inv, hnorm1]
  set g2 := algebraMap (unitDiskSubring K) (TateAlgebraO K (r + 1)) u * g1
  have hg2_coeff : ∀ J, g2.coeff J = (u : K) * g1.coeff J := fun J => by
    rw [tate_coeff_mul, Finset.sum_eq_single (0, J)]
    · change (if (0 : Fin (r + 1) →₀ ℕ) = 0 then (u : K) else 0) * g1.coeff J = _
      simp
    · intro p hp hne_p
      rw [mem_antidiag_iff] at hp
      by_cases h0 : p.1 = 0
      · exfalso; apply hne_p
        refine Prod.ext h0 ?_
        rw [h0, zero_add] at hp; exact hp
      · change (if p.1 = 0 then (u : K) else 0) * g1.coeff p.2 = 0
        simp [h0]
    · intro hnot; exact absurd (mem_antidiag_iff.mpr (zero_add J)) hnot
  have hbad_lt : ∀ J : Fin (r + 1) →₀ ℕ,
      (s < J (Fin.last r) ∨ (J (Fin.last r) = s ∧ J ≠ Finsupp.single (Fin.last r) s)) →
      ‖g2.coeff J‖ < 1 := by
    intro J hJ
    rw [hg2_coeff, norm_mul, hu_norm, one_mul]
    have h0 : residueMk K ⟨g1.coeff J, g1.norm_le_one J⟩ = 0 := by
      rw [← coeff_tateRed, hred1]; exact hzero J hJ
    exact (residueMk_eq_zero_iff _).mp h0
  classical
  have hfin : {J : Fin (r + 1) →₀ ℕ | ¬ ‖g2.coeff J‖ < (1 / 2 : ℝ)}.Finite := by
    have := g2.tendsto_zero.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))
    rw [Filter.eventually_cofinite] at this
    simpa [Real.dist_eq, abs_of_nonneg (norm_nonneg _)] using this
  let Sbad : Finset (Fin (r + 1) →₀ ℕ) :=
    hfin.toFinset.filter fun J =>
      s < J (Fin.last r) ∨ (J (Fin.last r) = s ∧ J ≠ Finsupp.single (Fin.last r) s)
  let ρ : ℝ := max (1 / 2 : ℝ)
    (if hS : Sbad.Nonempty then Sbad.sup' hS (fun J => ‖g2.coeff J‖) else 0)
  have hρ_nonneg : 0 ≤ ρ := le_trans (by norm_num) (le_max_left _ _)
  have hρ_lt : ρ < 1 := by
    refine max_lt (by norm_num) ?_
    split_ifs with hS
    · rw [Finset.sup'_lt_iff]
      intro J hJ
      exact hbad_lt J (Finset.mem_filter.mp hJ).2
    · norm_num
  refine ⟨c, s, hc, ρ, u, hu_norm, hρ_nonneg, hρ_lt, ?_, ?_⟩
  · rw [hg2_coeff]
    exact inv_mul_cancel₀ hcoeff1_ne
  · intro J hJ
    by_cases hlt : ‖g2.coeff J‖ < 1 / 2
    · exact hlt.le.trans (le_max_left _ _)
    · have hJS : J ∈ Sbad := Finset.mem_filter.mpr ⟨hfin.mem_toFinset.mpr hlt, hJ⟩
      have hS : Sbad.Nonempty := ⟨J, hJS⟩
      refine le_trans ?_ (le_max_right _ _)
      rw [dif_pos hS]
      exact Finset.le_sup' (fun J => ‖g2.coeff J‖) hJS

private theorem tateSeriesSum_summable {K : Type u} [NormedField K] [IsUltrametricDist K]
    [CompleteSpace K] {d : ℕ} (h : ℕ → TateAlgebraO K d) (B : ℕ → ℝ)
    (hB : ∀ n J, ‖(h n).coeff J‖ ≤ B n) (hlim : Tendsto B atTop (nhds 0)) (J : Fin d →₀ ℕ) :
    Summable (fun n : ℕ => (h n).coeff J) := by
  refine summable_of_tendsto_cofinite_zero ?_
  rw [Nat.cofinite_eq_atTop]
  refine squeeze_zero (fun n => norm_nonneg _) (fun n => hB n J) hlim

/-- Convergent infinite series of Tate elements with uniform norm bounds tending to `0`. -/
private noncomputable def tateSeriesSum {K : Type u} [NormedField K] [IsUltrametricDist K]
    [CompleteSpace K] {d : ℕ} (h : ℕ → TateAlgebraO K d) (B : ℕ → ℝ)
    (hB : ∀ n J, ‖(h n).coeff J‖ ≤ B n) (hlim : Tendsto B atTop (nhds 0)) :
    TateAlgebraO K d where
  coeff J := ∑' n : ℕ, (h n).coeff J
  norm_le_one J :=
    norm_tsum_le_of_forall_le (tateSeriesSum_summable h B hB hlim J) zero_le_one
      fun n => (h n).norm_le_one J
  tendsto_zero := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    have hε2 : (0 : ℝ) < ε / 2 := half_pos hε
    have hB_ev := (Metric.tendsto_nhds.mp hlim) (ε / 2) hε2
    rw [Filter.eventually_atTop] at hB_ev
    obtain ⟨N, hN⟩ := hB_ev
    classical
    have hfin_each : ∀ n : ℕ, {J : Fin d →₀ ℕ | ¬ ‖(h n).coeff J‖ < ε / 2}.Finite := fun n => by
      have := (h n).tendsto_zero.eventually (Iio_mem_nhds hε2)
      rw [Filter.eventually_cofinite] at this
      simpa [Real.dist_eq, abs_of_nonneg (norm_nonneg _)] using this
    let S : Finset (Fin d →₀ ℕ) := (Finset.range N).biUnion fun n => (hfin_each n).toFinset
    rw [Filter.eventually_cofinite]
    refine S.finite_toSet.subset ?_
    intro J hJ
    have hJ' : ¬ ‖∑' n : ℕ, (h n).coeff J‖ < ε := by
      simpa [Real.dist_eq, abs_of_nonneg (norm_nonneg _)] using hJ
    by_contra hnot
    apply hJ'
    have hle_half : ∀ n : ℕ, ‖(h n).coeff J‖ ≤ ε / 2 := by
      intro n
      by_cases hn : n < N
      · have hnot_n : J ∉ (hfin_each n).toFinset := by
          intro hmem; apply hnot
          exact Finset.mem_coe.mpr (Finset.mem_biUnion.mpr ⟨n, Finset.mem_range.mpr hn, hmem⟩)
        exact le_of_lt (by simpa using hnot_n)
      · have hBn : |B n| < ε / 2 := by
          have := hN n (not_lt.mp hn)
          simpa [Real.dist_eq] using this
        exact (hB n J).trans ((le_abs_self _).trans hBn.le)
    exact (norm_tsum_le_of_forall_le
      (tateSeriesSum_summable h B hB hlim J) hε2.le hle_half).trans_lt
      (half_lt_self hε)

private theorem norm_tateSeriesSum_le {K : Type u} [NormedField K] [IsUltrametricDist K]
    [CompleteSpace K] {d : ℕ} (h : ℕ → TateAlgebraO K d) (B : ℕ → ℝ)
    (hB : ∀ n J, ‖(h n).coeff J‖ ≤ B n) (hlim : Tendsto B atTop (nhds 0))
    {C : ℝ} (hC : 0 ≤ C) (hle : ∀ n J, ‖(h n).coeff J‖ ≤ C) (J : Fin d →₀ ℕ) :
    ‖(tateSeriesSum h B hB hlim).coeff J‖ ≤ C :=
  norm_tsum_le_of_forall_le (tateSeriesSum_summable h B hB hlim J) hC fun n => hle n J

private theorem tateSeriesSum_mul_right {K : Type u} [NormedField K] [IsUltrametricDist K]
    [CompleteSpace K] {d : ℕ} (h : ℕ → TateAlgebraO K d) (B : ℕ → ℝ)
    (hB : ∀ n J, ‖(h n).coeff J‖ ≤ B n) (hlim : Tendsto B atTop (nhds 0))
    (g : TateAlgebraO K d) :
    tateSeriesSum h B hB hlim * g =
      tateSeriesSum (fun n => h n * g) B
        (fun n J => by
          rw [tate_coeff_mul]
          refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg
            ((norm_nonneg _).trans (hB n 0)) fun p _ => ?_
          rw [norm_mul]
          exact (mul_le_of_le_one_right (norm_nonneg _) (g.norm_le_one p.2)).trans (hB n p.1))
        hlim := by
  refine tate_ext fun J => ?_
  rw [tate_coeff_mul]
  change ∑ p ∈ Finset.HasAntidiagonal.antidiagonal J,
      (∑' n : ℕ, (h n).coeff p.1) * g.coeff p.2 =
    ∑' n : ℕ, ∑ p ∈ Finset.HasAntidiagonal.antidiagonal J, (h n).coeff p.1 * g.coeff p.2
  simp_rw [← tsum_mul_right]
  rw [← Summable.tsum_finsetSum]
  intro p _
  exact (tateSeriesSum_summable h B hB hlim p.1).mul_right (g.coeff p.2)

private theorem tateSeriesSum_add {K : Type u} [NormedField K] [IsUltrametricDist K]
    [CompleteSpace K] {d : ℕ}
    (h₁ h₂ : ℕ → TateAlgebraO K d) (B₁ B₂ : ℕ → ℝ)
    (hB₁ : ∀ n J, ‖(h₁ n).coeff J‖ ≤ B₁ n) (hlim₁ : Tendsto B₁ atTop (nhds 0))
    (hB₂ : ∀ n J, ‖(h₂ n).coeff J‖ ≤ B₂ n) (hlim₂ : Tendsto B₂ atTop (nhds 0)) :
    tateSeriesSum h₁ B₁ hB₁ hlim₁ + tateSeriesSum h₂ B₂ hB₂ hlim₂ =
      tateSeriesSum (fun n => h₁ n + h₂ n) (fun n => max (B₁ n) (B₂ n))
        (fun n J => (IsUltrametricDist.norm_add_le_max _ _).trans (max_le_max (hB₁ n J) (hB₂ n J)))
        (by simpa [max_self] using hlim₁.max hlim₂) := by
  refine tate_ext fun J => ?_
  change (∑' n : ℕ, (h₁ n).coeff J) + (∑' n : ℕ, (h₂ n).coeff J) =
    ∑' n : ℕ, ((h₁ n).coeff J + (h₂ n).coeff J)
  exact ((tateSeriesSum_summable h₁ B₁ hB₁ hlim₁ J).tsum_add
    (tateSeriesSum_summable h₂ B₂ hB₂ hlim₂ J)).symm

private noncomputable def sliceNormBound {K : Type u} [NormedField K] [IsUltrametricDist K]
    {r : ℕ} (f : TateAlgebraO K (r + 1)) (m : ℕ) : ℝ :=
  ⨆ I : Fin r →₀ ℕ, ‖(sliceLast f m).coeff I‖

private theorem norm_sliceLast_le_bound {K : Type u} [NormedField K] [IsUltrametricDist K]
    {r : ℕ} (f : TateAlgebraO K (r + 1)) (m : ℕ) (I : Fin r →₀ ℕ) :
    ‖(sliceLast f m).coeff I‖ ≤ sliceNormBound f m :=
  le_ciSup (f := fun J : Fin r →₀ ℕ => ‖(sliceLast f m).coeff J‖)
    ⟨1, by rintro _ ⟨J, rfl⟩; exact (sliceLast f m).norm_le_one J⟩ I

private theorem sliceNormBound_le_of_forall_le {K : Type u} [NormedField K] [IsUltrametricDist K]
    {r : ℕ} (f : TateAlgebraO K (r + 1)) {C : ℝ}
    (hf : ∀ J, ‖f.coeff J‖ ≤ C) (m : ℕ) :
    sliceNormBound f m ≤ C :=
  ciSup_le fun I => hf (snocFinsupp I m)

private theorem sliceNormBound_tendsto {K : Type u} [NormedField K] [IsUltrametricDist K]
    {r : ℕ} (f : TateAlgebraO K (r + 1)) :
    Tendsto (sliceNormBound f) atTop (nhds 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hε2 : (0 : ℝ) < ε / 2 := half_pos hε
  have hfin : {J : Fin (r + 1) →₀ ℕ | ¬ ‖f.coeff J‖ < ε / 2}.Finite := by
    have := f.tendsto_zero.eventually (Iio_mem_nhds hε2)
    rw [Filter.eventually_cofinite] at this
    simpa [Real.dist_eq, abs_of_nonneg (norm_nonneg _)] using this
  classical
  let N : ℕ := hfin.toFinset.sup (fun J => J (Fin.last r)) + 1
  rw [Filter.eventually_atTop]
  refine ⟨N, fun m hm => ?_⟩
  have hnonneg : 0 ≤ sliceNormBound f m :=
    (norm_nonneg _).trans (norm_sliceLast_le_bound f m 0)
  have hle : sliceNormBound f m ≤ ε / 2 := by
    refine ciSup_le fun I => ?_
    change ‖f.coeff (snocFinsupp I m)‖ ≤ ε / 2
    have hnot : snocFinsupp I m ∉ hfin.toFinset := by
      intro hmem
      have h1 : (snocFinsupp I m) (Fin.last r) ≤ hfin.toFinset.sup (fun J => J (Fin.last r)) :=
        Finset.le_sup (f := fun J => J (Fin.last r)) hmem
      simp only [snocFinsupp_last] at h1
      omega
    exact le_of_lt (by simpa using hnot)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hnonneg]
  exact hle.trans_lt (half_lt_self hε)

private theorem norm_embedInit_mul_le {K : Type u} [NormedField K] [IsUltrametricDist K]
    {r : ℕ} (a : TateAlgebraO K r) (b : TateAlgebraO K (r + 1)) {C : ℝ} (hC : 0 ≤ C)
    (ha : ∀ I, ‖a.coeff I‖ ≤ C) (J : Fin (r + 1) →₀ ℕ) :
    ‖(embedInit a * b).coeff J‖ ≤ C := by
  rw [tate_coeff_mul]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg hC fun p _ => ?_
  rw [norm_mul]
  have h1 : ‖(embedInit a).coeff p.1‖ ≤ C := by
    change ‖if p.1 (Fin.last r) = 0 then a.coeff (initFinsupp p.1) else 0‖ ≤ C
    split_ifs
    · exact ha _
    · rw [norm_zero]; exact hC
  exact (mul_le_of_le_one_right (norm_nonneg _) (b.norm_le_one p.2)).trans h1

/-- Monomial Euclidean division by a monic polynomial `P₀` of degree `s` in `T_last`. -/
private noncomputable def monoDiv {K : Type u} [NormedField K] [IsUltrametricDist K] {r : ℕ}
    (P₀ : TateAlgebraO K (r + 1)) (s : ℕ) :
    ℕ → TateAlgebraO K (r + 1) × TateAlgebraO K (r + 1)
  | 0 => if s = 0 then (1, 0) else (0, 1)
  | m + 1 =>
    let qr := monoDiv P₀ s m
    if s = 0 then
      (tateX (Fin.last r) * qr.1, 0)
    else
      let c := sliceLast qr.2 (s - 1)
      (tateX (Fin.last r) * qr.1 + embedInit c,
       tateX (Fin.last r) * qr.2 - embedInit c * P₀)

private theorem monoDiv_spec {K : Type u} [NormedField K] [IsUltrametricDist K] {r : ℕ}
    (P₀ : TateAlgebraO K (r + 1)) (s : ℕ)
    (hP₀_lead : P₀.coeff (Finsupp.single (Fin.last r) s) = 1)
    (hP₀_hi : ∀ J : Fin (r + 1) →₀ ℕ,
      (s < J (Fin.last r) ∨ (J (Fin.last r) = s ∧ J ≠ Finsupp.single (Fin.last r) s)) →
      P₀.coeff J = 0)
    (m : ℕ) :
    tateX (Fin.last r) ^ m = (monoDiv P₀ s m).1 * P₀ + (monoDiv P₀ s m).2 ∧
    ∀ J : Fin (r + 1) →₀ ℕ, s ≤ J (Fin.last r) → (monoDiv P₀ s m).2.coeff J = 0 := by
  have hP₀_eq_one_if_zero : s = 0 → P₀ = 1 := fun hs0 => by
    subst hs0
    refine tate_ext fun J => ?_
    rw [tate_coeff_one]
    by_cases hJ : J = 0
    · subst hJ
      simpa [Finsupp.single_zero] using hP₀_lead
    · rw [if_neg hJ]
      by_cases hlast : J (Fin.last r) = 0
      · exact hP₀_hi J (Or.inr ⟨hlast, by simpa [Finsupp.single_zero] using hJ⟩)
      · exact hP₀_hi J (Or.inl (Nat.pos_of_ne_zero hlast))
  induction m with
  | zero =>
    unfold monoDiv
    split_ifs with hs0
    · rw [pow_zero, one_mul, add_zero, hP₀_eq_one_if_zero hs0]
      exact ⟨rfl, fun _ _ => by simp [tate_coeff_zero]⟩
    · refine ⟨by rw [pow_zero, zero_mul, zero_add], fun J hJ => ?_⟩
      rw [tate_coeff_one, if_neg]
      intro h0; subst h0; simp at hJ; omega
  | succ m ih =>
    unfold monoDiv
    dsimp only
    split_ifs with hs0
    · refine ⟨?_, fun _ _ => by simp [tate_coeff_zero]⟩
      have hP1 : P₀ = 1 := hP₀_eq_one_if_zero hs0
      have h2 : (monoDiv P₀ s m).2 = 0 := tate_ext fun J => by
        rw [tate_coeff_zero]; exact ih.2 J (by omega)
      have h1 : tateX (Fin.last r) ^ m = (monoDiv P₀ s m).1 := by
        have := ih.1
        rw [h2, add_zero, hP1, mul_one] at this
        simpa [hP1] using this
      rw [add_zero, pow_succ', mul_assoc, hP1, mul_one, ← hP1, ← h1]
    · set qr := monoDiv P₀ s m
      set c := sliceLast qr.2 (s - 1)
      refine ⟨?_, ?_⟩
      · calc tateX (Fin.last r) ^ (m + 1)
            = tateX (Fin.last r) * (qr.1 * P₀ + qr.2) := by rw [pow_succ', ih.1]
          _ = (tateX (Fin.last r) * qr.1 + embedInit c) * P₀ +
              (tateX (Fin.last r) * qr.2 - embedInit c * P₀) := by ring
      · intro J hJ
        have hX_mul : (tateX (Fin.last r) * qr.2).coeff J =
            if J (Fin.last r) = s then c.coeff (initFinsupp J) else 0 := by
          rw [tate_coeff_mul]
          have hpos : 0 < J (Fin.last r) := by omega
          let Jprev : Fin (r + 1) →₀ ℕ := snocFinsupp (initFinsupp J) (J (Fin.last r) - 1)
          rw [Finset.sum_eq_single (Finsupp.single (Fin.last r) 1, Jprev)]
          · change (if Finsupp.single (Fin.last r) 1 = Finsupp.single (Fin.last r) 1
              then (1 : K) else 0) *
                qr.2.coeff Jprev = _
            rw [if_pos rfl, one_mul]
            split_ifs with heq
            · change qr.2.coeff (snocFinsupp (initFinsupp J) (J (Fin.last r) - 1)) =
                qr.2.coeff (snocFinsupp (initFinsupp J) (s - 1))
              rw [heq]
            · exact ih.2 Jprev (by simp [Jprev, snocFinsupp_last]; omega)
          · intro p hp hne
            rw [mem_antidiag_iff] at hp
            by_cases h1 : p.1 = Finsupp.single (Fin.last r) 1
            · exfalso; apply hne
              refine Prod.ext h1 ?_
              ext j; refine Fin.lastCases ?_ ?_ j
              · have := congr_arg (fun a : Fin (r + 1) →₀ ℕ => a (Fin.last r)) hp
                simp only [Finsupp.add_apply, h1, Finsupp.single_eq_same, Jprev,
                  snocFinsupp_last] at this ⊢
                omega
              · intro i
                have := congr_arg (fun a : Fin (r + 1) →₀ ℕ => a i.castSucc) hp
                rw [h1, Finsupp.add_apply, Finsupp.single_eq_of_ne (Fin.castSucc_lt_last i).ne,
                  zero_add] at this
                simpa [Jprev, snocFinsupp, initFinsupp] using this
            · change (if p.1 = Finsupp.single (Fin.last r) 1 then (1 : K) else 0) *
                qr.2.coeff p.2 = 0
              simp [h1]
          · intro hnot; exfalso; apply hnot
            rw [mem_antidiag_iff]
            ext j; refine Fin.lastCases ?_ ?_ j
            · simp only [Finsupp.add_apply, Finsupp.single_eq_same, Jprev, snocFinsupp_last]
              omega
            · intro i
              simp [Jprev, snocFinsupp, initFinsupp, Fin.castSucc_ne_last]
        have hcP_mul : (embedInit c * P₀).coeff J =
            if J (Fin.last r) = s then c.coeff (initFinsupp J) else 0 := by
          rw [tate_coeff_mul]
          split_ifs with heq
          · rw [Finset.sum_eq_single (snocFinsupp (initFinsupp J) 0, Finsupp.single (Fin.last r) s)]
            · rw [hP₀_lead, mul_one]
              change (if (snocFinsupp (initFinsupp J) 0) (Fin.last r) = 0 then _ else 0) = _
              simp [snocFinsupp_last, initFinsupp_snoc]
            · intro p hp hne
              rw [mem_antidiag_iff] at hp
              by_cases h1 : p.1 (Fin.last r) = 0
              · have h2last : p.2 (Fin.last r) = s := by
                  have := congr_arg (fun a : Fin (r + 1) →₀ ℕ => a (Fin.last r)) hp
                  simp only [Finsupp.add_apply, h1, zero_add, heq] at this; exact this
                by_cases h2 : p.2 = Finsupp.single (Fin.last r) s
                · exfalso; apply hne
                  refine Prod.ext ?_ h2
                  ext j; refine Fin.lastCases ?_ ?_ j
                  · simp [h1, snocFinsupp_last]
                  · intro i
                    have := congr_arg (fun a : Fin (r + 1) →₀ ℕ => a i.castSucc) hp
                    rw [h2, Finsupp.add_apply, Finsupp.single_eq_of_ne (Fin.castSucc_lt_last i).ne,
                      add_zero] at this
                    simpa [snocFinsupp, initFinsupp] using this
                · rw [hP₀_hi p.2 (Or.inr ⟨h2last, h2⟩), mul_zero]
              · change (if p.1 (Fin.last r) = 0 then _ else 0) * P₀.coeff p.2 = 0
                simp [h1]
            · intro hnot; exfalso; apply hnot
              rw [mem_antidiag_iff]
              ext j; refine Fin.lastCases ?_ ?_ j
              · simp [snocFinsupp_last, heq]
              · intro i; simp [snocFinsupp, initFinsupp, Fin.castSucc_ne_last]
          · refine Finset.sum_eq_zero fun p hp => ?_
            rw [mem_antidiag_iff] at hp
            by_cases h1 : p.1 (Fin.last r) = 0
            · have h2gt : s < p.2 (Fin.last r) := by
                have := congr_arg (fun a : Fin (r + 1) →₀ ℕ => a (Fin.last r)) hp
                simp only [Finsupp.add_apply, h1, zero_add] at this; omega
              rw [hP₀_hi p.2 (Or.inl h2gt), mul_zero]
            · change (if p.1 (Fin.last r) = 0 then _ else 0) * P₀.coeff p.2 = 0
              simp [h1]
        rw [tate_coeff_sub, hX_mul, hcP_mul, sub_self]

/-- Exact Euclidean division in `O⟨T_0,...,T_r⟩` by a monic polynomial `P₀` in `T_last`. -/
private noncomputable def euclidDiv_tate {K : Type u} [NormedField K] [IsUltrametricDist K]
    [CompleteSpace K] {r : ℕ} (P₀ : TateAlgebraO K (r + 1)) (s : ℕ)
    (f : TateAlgebraO K (r + 1)) : TateAlgebraO K (r + 1) × TateAlgebraO K (r + 1) :=
  (tateSeriesSum (fun m => embedInit (sliceLast f m) * (monoDiv P₀ s m).1)
    (sliceNormBound f)
    (fun m J => norm_embedInit_mul_le _ _
      ((norm_nonneg _).trans (norm_sliceLast_le_bound f m 0)) (norm_sliceLast_le_bound f m) J)
    (sliceNormBound_tendsto f),
   tateSeriesSum (fun m => embedInit (sliceLast f m) * (monoDiv P₀ s m).2)
    (sliceNormBound f)
    (fun m J => norm_embedInit_mul_le _ _
      ((norm_nonneg _).trans (norm_sliceLast_le_bound f m 0)) (norm_sliceLast_le_bound f m) J)
    (sliceNormBound_tendsto f))

private theorem euclidDiv_tate_spec {K : Type u} [NormedField K] [IsUltrametricDist K]
    [CompleteSpace K] {r : ℕ} (P₀ : TateAlgebraO K (r + 1)) (s : ℕ)
    (hP₀_lead : P₀.coeff (Finsupp.single (Fin.last r) s) = 1)
    (hP₀_hi : ∀ J : Fin (r + 1) →₀ ℕ,
      (s < J (Fin.last r) ∨ (J (Fin.last r) = s ∧ J ≠ Finsupp.single (Fin.last r) s)) →
      P₀.coeff J = 0)
    (f : TateAlgebraO K (r + 1)) :
    f = (euclidDiv_tate P₀ s f).1 * P₀ + (euclidDiv_tate P₀ s f).2 ∧
    (∀ J : Fin (r + 1) →₀ ℕ, s ≤ J (Fin.last r) → (euclidDiv_tate P₀ s f).2.coeff J = 0) ∧
    (∀ {C : ℝ}, 0 ≤ C → (∀ J, ‖f.coeff J‖ ≤ C) →
      (∀ J, ‖(euclidDiv_tate P₀ s f).1.coeff J‖ ≤ C) ∧
      (∀ J, ‖(euclidDiv_tate P₀ s f).2.coeff J‖ ≤ C)) := by
  refine ⟨?_, ?_, ?_⟩
  · unfold euclidDiv_tate
    dsimp only
    rw [tateSeriesSum_mul_right, tateSeriesSum_add]
    refine tate_ext fun J => ?_
    change f.coeff J =
      ∑' m : ℕ, (embedInit (sliceLast f m) * (monoDiv P₀ s m).1 * P₀ +
        embedInit (sliceLast f m) * (monoDiv P₀ s m).2).coeff J
    have hterm : ∀ m : ℕ,
        embedInit (sliceLast f m) * (monoDiv P₀ s m).1 * P₀ +
          embedInit (sliceLast f m) * (monoDiv P₀ s m).2 =
        embedInit (sliceLast f m) * tateX (Fin.last r) ^ m := fun m => by
      rw [mul_assoc, ← mul_add, ← (monoDiv_spec P₀ s hP₀_lead hP₀_hi m).1]
    simp_rw [hterm, coeff_embedInit_mul_X_pow]
    rw [tsum_eq_single (J (Fin.last r))]
    · rw [if_pos rfl]
      change f.coeff J = f.coeff (snocFinsupp (initFinsupp J) (J (Fin.last r)))
      rw [snocFinsupp_init_last]
    · intro m hm; rw [if_neg (Ne.symm hm)]
  · intro J hJ
    change ∑' m : ℕ, (embedInit (sliceLast f m) * (monoDiv P₀ s m).2).coeff J = 0
    have h0 : ∀ m : ℕ, (embedInit (sliceLast f m) * (monoDiv P₀ s m).2).coeff J = 0 := fun m => by
      rw [tate_coeff_mul]
      refine Finset.sum_eq_zero fun p hp => ?_
      rw [mem_antidiag_iff] at hp
      by_cases h1 : p.1 (Fin.last r) = 0
      · have h2 : s ≤ p.2 (Fin.last r) := by
          have := congr_arg (fun a : Fin (r + 1) →₀ ℕ => a (Fin.last r)) hp
          simp only [Finsupp.add_apply, h1, zero_add] at this; omega
        rw [(monoDiv_spec P₀ s hP₀_lead hP₀_hi m).2 p.2 h2, mul_zero]
      · change (if p.1 (Fin.last r) = 0 then _ else 0) * _ = 0
        simp [h1]
    simp [h0]
  · intro C hC hle
    refine ⟨fun J => ?_, fun J => ?_⟩
    · unfold euclidDiv_tate; dsimp only
      exact norm_tateSeriesSum_le _ _ _ _ hC (fun m J' =>
        norm_embedInit_mul_le _ _ hC (fun I => hle (snocFinsupp I m)) J') J
    · unfold euclidDiv_tate; dsimp only
      exact norm_tateSeriesSum_le _ _ _ _ hC (fun m J' =>
        norm_embedInit_mul_le _ _ hC (fun I => hle (snocFinsupp I m)) J') J

/-- Weierstrass Division in `O⟨T_0,...,T_r⟩` by a distinguished element `g`. -/
private theorem weierstrass_div {K : Type u} [NormedField K] [IsUltrametricDist K]
    [CompleteSpace K] {r s : ℕ} {ρ : ℝ} {g : TateAlgebraO K (r + 1)}
    (hg : IsDistinguished g s ρ) (f : TateAlgebraO K (r + 1)) :
    ∃ (Q : TateAlgebraO K (r + 1)) (R : Fin s → TateAlgebraO K r),
      f = Q * g + ∑ k : Fin s, embedInit (R k) * tateX (Fin.last r) ^ k.val := by
  obtain ⟨hρ0, hρ1, hg_lead, hg_hi⟩ := hg
  let P₀ : TateAlgebraO K (r + 1) :=
    { coeff := fun J =>
        if J (Fin.last r) < s then g.coeff J
        else if J = Finsupp.single (Fin.last r) s then 1 else 0
      norm_le_one := fun J => by split_ifs; exact g.norm_le_one J; simp; simp
      tendsto_zero := by
        refine squeeze_zero (fun _ => norm_nonneg _) (g := fun J =>
          if J = Finsupp.single (Fin.last r) s then (1 : ℝ) else ‖g.coeff J‖) ?_ ?_
        · intro J; split_ifs with h1 h2
          · exfalso; subst h2; simp at h1
          · exact le_rfl
          · simp
          · simp
        · rw [Metric.tendsto_nhds]
          intro ε hε
          have hfin := g.tendsto_zero.eventually (Iio_mem_nhds hε)
          rw [Filter.eventually_cofinite] at hfin ⊢
          classical
          refine (insert (Finsupp.single (Fin.last r) s) hfin.toFinset).finite_toSet.subset ?_
          intro J hJ
          by_contra hnot
          have hne : J ≠ Finsupp.single (Fin.last r) s := fun heq => by
            apply hnot; rw [heq]; exact Finset.mem_coe.mpr (Finset.mem_insert_self _ _)
          have hnot_g : J ∉ hfin.toFinset := fun hmem =>
            hnot (Finset.mem_coe.mpr (Finset.mem_insert_of_mem hmem))
          have hlt : ‖g.coeff J‖ < ε := by simpa using hnot_g
          have hJ' : ¬ |if J = Finsupp.single (Fin.last r) s then (1 : ℝ) else ‖g.coeff J‖|
              < ε := by
            simpa [Real.dist_eq] using hJ
          rw [if_neg hne, abs_of_nonneg (norm_nonneg _)] at hJ'
          exact hJ' hlt }
  have hP₀_lead : P₀.coeff (Finsupp.single (Fin.last r) s) = 1 := by
    change (if (Finsupp.single (Fin.last r) s) (Fin.last r) < s then _ else
      if Finsupp.single (Fin.last r) s = Finsupp.single (Fin.last r) s then 1 else 0) = 1
    simp
  have hP₀_hi : ∀ J : Fin (r + 1) →₀ ℕ,
      (s < J (Fin.last r) ∨ (J (Fin.last r) = s ∧ J ≠ Finsupp.single (Fin.last r) s)) →
      P₀.coeff J = 0 := by
    intro J hJ
    change (if J (Fin.last r) < s then _ else
      if J = Finsupp.single (Fin.last r) s then 1 else 0) = 0
    rcases hJ with hgt | ⟨heq, hne⟩
    · rw [if_neg (by omega), if_neg]
      intro h0; subst h0; simp at hgt
    · rw [if_neg (by omega), if_neg hne]
  let w : TateAlgebraO K (r + 1) := g - P₀
  have hw_le : ∀ J, ‖w.coeff J‖ ≤ ρ := by
    intro J
    rw [tate_coeff_sub]
    change ‖g.coeff J - (if J (Fin.last r) < s then g.coeff J
      else if J = Finsupp.single (Fin.last r) s then 1 else 0)‖ ≤ ρ
    by_cases hlt : J (Fin.last r) < s
    · rw [if_pos hlt, sub_self, norm_zero]; exact hρ0
    · rw [if_neg hlt]
      by_cases heq : J = Finsupp.single (Fin.last r) s
      · rw [if_pos heq, heq, hg_lead, sub_self, norm_zero]; exact hρ0
      · rw [if_neg heq, sub_zero]
        by_cases hgt : s < J (Fin.last r)
        · exact hg_hi J (Or.inl hgt)
        · exact hg_hi J (Or.inr ⟨by omega, heq⟩)
  let seqF : ℕ → TateAlgebraO K (r + 1) := Nat.rec f (fun _ fn => -((euclidDiv_tate P₀ s fn).1 * w))
  let seqQ : ℕ → TateAlgebraO K (r + 1) := fun n => (euclidDiv_tate P₀ s (seqF n)).1
  let seqR : ℕ → TateAlgebraO K (r + 1) := fun n => (euclidDiv_tate P₀ s (seqF n)).2
  have hnorm_F : ∀ n J, ‖(seqF n).coeff J‖ ≤ ρ ^ n := by
    intro n
    induction n with
    | zero => intro J; rw [pow_zero]; exact f.norm_le_one J
    | succ m ih =>
      intro J
      change ‖(-((euclidDiv_tate P₀ s (seqF m)).1 * w)).coeff J‖ ≤ ρ ^ (m + 1)
      rw [tate_coeff_neg, norm_neg, tate_coeff_mul]
      have hQ_le :=
        ((euclidDiv_tate_spec P₀ s hP₀_lead hP₀_hi (seqF m)).2.2 (pow_nonneg hρ0 m) ih).1
      refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg
        (pow_nonneg hρ0 (m + 1)) fun p _ => ?_
      rw [norm_mul, pow_succ]
      exact mul_le_mul (hQ_le p.1) (hw_le p.2) (norm_nonneg _) (pow_nonneg hρ0 m)
  have hnorm_Q : ∀ n J, ‖(seqQ n).coeff J‖ ≤ ρ ^ n := fun n =>
    ((euclidDiv_tate_spec P₀ s hP₀_lead hP₀_hi (seqF n)).2.2 (pow_nonneg hρ0 n) (hnorm_F n)).1
  have hnorm_R : ∀ n J, ‖(seqR n).coeff J‖ ≤ ρ ^ n := fun n =>
    ((euclidDiv_tate_spec P₀ s hP₀_lead hP₀_hi (seqF n)).2.2 (pow_nonneg hρ0 n) (hnorm_F n)).2
  have hlim_ρ : Tendsto (fun n : ℕ => ρ ^ n) atTop (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one hρ0 hρ1
  let Q : TateAlgebraO K (r + 1) := tateSeriesSum seqQ (fun n => ρ ^ n) hnorm_Q hlim_ρ
  let Rtot : TateAlgebraO K (r + 1) := tateSeriesSum seqR (fun n => ρ ^ n) hnorm_R hlim_ρ
  have hRtot_hi : ∀ J : Fin (r + 1) →₀ ℕ, s ≤ J (Fin.last r) → Rtot.coeff J = 0 := by
    intro J hJ
    change ∑' n : ℕ, (seqR n).coeff J = 0
    have h0 : ∀ n, (seqR n).coeff J = 0 := fun n =>
      (euclidDiv_tate_spec P₀ s hP₀_lead hP₀_hi (seqF n)).2.1 J hJ
    simp [h0]
  have hRtot_decomp : Rtot =
      ∑ k : Fin s, embedInit (sliceLast Rtot k.val) * tateX (Fin.last r) ^ k.val := by
    refine tate_ext fun J => ?_
    have hsum_coeff : (∑ k : Fin s,
        embedInit (sliceLast Rtot k.val) * tateX (Fin.last r) ^ k.val).coeff J =
        ∑ k : Fin s, (embedInit (sliceLast Rtot k.val) * tateX (Fin.last r) ^ k.val).coeff J := by
      let evJ : TateAlgebraO K (r + 1) →+ K :=
        { toFun := fun a => a.coeff J
          map_zero' := tate_coeff_zero J
          map_add' := fun a b => tate_coeff_add a b J }
      exact map_sum evJ _ _
    rw [hsum_coeff]
    simp_rw [coeff_embedInit_mul_X_pow]
    by_cases hlt : J (Fin.last r) < s
    · rw [Finset.sum_eq_single ⟨J (Fin.last r), hlt⟩]
      · rw [if_pos rfl]
        change Rtot.coeff J = Rtot.coeff (snocFinsupp (initFinsupp J) (J (Fin.last r)))
        rw [snocFinsupp_init_last]
      · intro k _ hk
        rw [if_neg]; intro heq; exact hk (Fin.ext heq.symm)
      · intro hnot; exact absurd (Finset.mem_univ _) hnot
    · rw [hRtot_hi J (not_lt.mp hlt)]
      symm
      refine Finset.sum_eq_zero fun k _ => ?_
      rw [if_neg]; omega
  have htele : ∀ N : ℕ,
      f - (∑ n ∈ Finset.range N, seqQ n) * g - ∑ n ∈ Finset.range N, seqR n = seqF N := by
    intro N
    induction N with
    | zero => simp [seqF]
    | succ m ih =>
      rw [Finset.sum_range_succ, Finset.sum_range_succ, add_mul]
      have hdiv := (euclidDiv_tate_spec P₀ s hP₀_lead hP₀_hi (seqF m)).1
      have hg_split : g = P₀ + w := by simp [w]
      calc f - ((∑ n ∈ Finset.range m, seqQ n) * g + seqQ m * g) -
              ((∑ n ∈ Finset.range m, seqR n) + seqR m)
          = (f - (∑ n ∈ Finset.range m, seqQ n) * g - ∑ n ∈ Finset.range m, seqR n) -
              seqQ m * (P₀ + w) - seqR m := by rw [← hg_split]; ring
        _ = (seqQ m * P₀ + seqR m) - seqQ m * (P₀ + w) - seqR m := by rw [ih, ← hdiv]
        _ = -(seqQ m * w) := by ring
        _ = seqF (m + 1) := rfl
  refine ⟨Q, fun k => sliceLast Rtot k.val, ?_⟩
  rw [← hRtot_decomp]
  refine tate_ext fun J => ?_
  have hlim_part : Tendsto (fun N : ℕ =>
      (∑ n ∈ Finset.range N, (seqQ n * g).coeff J) + ∑ n ∈ Finset.range N, (seqR n).coeff J)
      atTop (nhds ((Q * g + Rtot).coeff J)) := by
    have hnorm_Qg : ∀ n J', ‖(seqQ n * g).coeff J'‖ ≤ ρ ^ n := fun n J' => by
      rw [tate_coeff_mul]
      refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (pow_nonneg hρ0 n) fun p _ => ?_
      rw [norm_mul]
      exact (mul_le_of_le_one_right (norm_nonneg _) (g.norm_le_one p.2)).trans (hnorm_Q n p.1)
    have hQg : Q * g = tateSeriesSum (fun n => seqQ n * g) (fun n => ρ ^ n) hnorm_Qg hlim_ρ :=
      tateSeriesSum_mul_right seqQ (fun n => ρ ^ n) hnorm_Q hlim_ρ g
    rw [tate_coeff_add, hQg]
    exact (tateSeriesSum_summable (fun n => seqQ n * g) (fun n => ρ ^ n)
      hnorm_Qg hlim_ρ J).hasSum.tendsto_sum_nat.add
      (tateSeriesSum_summable seqR (fun n => ρ ^ n) hnorm_R hlim_ρ J).hasSum.tendsto_sum_nat
  have hlim_tele : Tendsto (fun N : ℕ =>
      (∑ n ∈ Finset.range N, (seqQ n * g).coeff J) + ∑ n ∈ Finset.range N, (seqR n).coeff J)
      atTop (nhds (f.coeff J)) := by
    have hEq : ∀ N : ℕ,
        (∑ n ∈ Finset.range N, (seqQ n * g).coeff J) + ∑ n ∈ Finset.range N, (seqR n).coeff J =
        f.coeff J - (seqF N).coeff J := fun N => by
      have hN := congr_arg (fun a : TateAlgebraO K (r + 1) => a.coeff J) (htele N)
      have hsumQ : ((∑ n ∈ Finset.range N, seqQ n) * g).coeff J =
          ∑ n ∈ Finset.range N, (seqQ n * g).coeff J := by
        rw [Finset.sum_mul]
        let evJ : TateAlgebraO K (r + 1) →+ K :=
          { toFun := fun a => a.coeff J
            map_zero' := tate_coeff_zero J
            map_add' := fun a b => tate_coeff_add a b J }
        exact map_sum evJ _ _
      have hsumR : (∑ n ∈ Finset.range N, seqR n).coeff J =
          ∑ n ∈ Finset.range N, (seqR n).coeff J := by
        let evJ : TateAlgebraO K (r + 1) →+ K :=
          { toFun := fun a => a.coeff J
            map_zero' := tate_coeff_zero J
            map_add' := fun a b => tate_coeff_add a b J }
        exact map_sum evJ _ _
      rw [tate_coeff_sub, tate_coeff_sub, hsumQ, hsumR] at hN
      linear_combination -hN
    simp_rw [hEq]
    have hF0 : Tendsto (fun N : ℕ => (seqF N).coeff J) atTop (nhds 0) :=
      tendsto_zero_iff_norm_tendsto_zero.mpr
        (squeeze_zero (fun _ => norm_nonneg _) (fun N => hnorm_F N J) hlim_ρ)
    simpa using tendsto_const_nhds.sub hF0
  exact tendsto_nhds_unique hlim_tele hlim_part

/-- Tate Noether Normalization: every nontrivial `O`-torsion-free quotient of `O⟨T₁,…,T_m⟩`
has an injective module-finite `O`-algebra map from `O⟨S₁,…,S_r⟩` for some `r ≤ m`. -/
private theorem tate_noether_normalization {K : Type u} [NormedField K] [IsUltrametricDist K]
    [CompleteSpace K] :
    ∀ {m : ℕ} {R : Type u} [CommRing R] [Algebra (unitDiskSubring K) R] [Nontrivial R]
      (π : TateAlgebraO K m →ₐ[unitDiskSubring K] R),
      Function.Surjective π →
      (∀ (c : unitDiskSubring K) (x : R), c ≠ 0 → c • x = 0 → x = 0) →
      ∃ (r : ℕ) (φ : TateAlgebraO K r →ₐ[unitDiskSubring K] R),
        r ≤ m ∧ Function.Injective φ ∧
        ∃ (q : ℕ) (gen : Fin q → R), ∀ x : R,
          ∃ coeffs : Fin q → TateAlgebraO K r, x = ∑ i : Fin q, φ (coeffs i) * gen i
  | 0, R, _, _, hnt, π, hsurj, htf => by
    refine ⟨0, π, le_rfl, ?_, 1, fun _ => 1, fun x => ?_⟩
    · rw [injective_iff_map_eq_zero]
      intro f hf
      have hf_eq : f = algebraMap (unitDiskSubring K) (TateAlgebraO K 0)
          ⟨f.coeff 0, f.norm_le_one 0⟩ := tate_ext fun I => by
        have hI : I = 0 := Subsingleton.elim I 0
        subst hI
        change f.coeff 0 = if (0 : Fin 0 →₀ ℕ) = 0 then f.coeff 0 else 0
        simp
      have h1 : (⟨f.coeff 0, f.norm_le_one 0⟩ : unitDiskSubring K) • (1 : R) = 0 := by
        rw [Algebra.smul_def, mul_one, ← π.commutes, ← hf_eq, hf]
      have hc0 : (⟨f.coeff 0, f.norm_le_one 0⟩ : unitDiskSubring K) = 0 := by
        by_contra hne
        exact one_ne_zero (htf _ 1 hne h1)
      have hfc0 : f.coeff 0 = 0 := congr_arg Subtype.val hc0
      refine tate_ext fun I => ?_
      rw [Subsingleton.elim I 0, hfc0, tate_coeff_zero]
    · obtain ⟨f, rfl⟩ := hsurj x
      exact ⟨fun _ => f, by simp⟩
  | m + 1, R, _, _, hnt, π, hsurj, htf => by
    by_cases hinj : Function.Injective π
    · refine ⟨m + 1, π, le_rfl, hinj, 1, fun _ => 1, fun x => ?_⟩
      obtain ⟨f, rfl⟩ := hsurj x
      exact ⟨fun _ => f, by simp⟩
    · have hex : ∃ f : TateAlgebraO K (m + 1), f ≠ 0 ∧ π f = 0 := by
        by_contra hall
        push Not at hall
        apply hinj
        rw [injective_iff_map_eq_zero]
        intro f hf
        by_contra hne
        exact hall f hne hf
      obtain ⟨f, hf_ne, hf_ker⟩ := hex
      obtain ⟨I₀, hf0_ne, hI₀_max⟩ := exists_max_coeff hf_ne
      have hI₀_pos : 0 < ‖f.coeff I₀‖ := norm_pos_iff.mpr hf0_ne
      let g : TateAlgebraO K (m + 1) :=
        { coeff := fun I => (f.coeff I₀)⁻¹ * f.coeff I
          norm_le_one := fun I => by
            rw [norm_mul, norm_inv]
            exact (inv_mul_le_iff₀ hI₀_pos).mpr (by simpa using hI₀_max I)
          tendsto_zero := by
            have := f.tendsto_zero.const_mul ‖(f.coeff I₀)⁻¹‖
            simpa [norm_mul, mul_zero] using this }
      have hf_eq : f = (⟨f.coeff I₀, f.norm_le_one I₀⟩ : unitDiskSubring K) • g :=
        tate_ext fun I => by
        rw [Algebra.smul_def, tate_coeff_mul, Finset.sum_eq_single (0, I)]
        · change f.coeff I = (if (0 : Fin (m + 1) →₀ ℕ) = 0 then f.coeff I₀ else 0) *
              ((f.coeff I₀)⁻¹ * f.coeff I)
          rw [if_pos rfl, ← mul_assoc, mul_inv_cancel₀ hf0_ne, one_mul]
        · intro p hp hne
          rw [mem_antidiag_iff] at hp
          by_cases h0 : p.1 = 0
          · exfalso; apply hne
            refine Prod.ext h0 ?_
            rw [h0, zero_add] at hp; exact hp
          · change (if p.1 = 0 then f.coeff I₀ else 0) * g.coeff p.2 = 0
            simp [h0]
        · intro hnot; exact absurd (mem_antidiag_iff.mpr (zero_add I)) hnot
      have hg_ker : π g = 0 := by
        have hsmul : (⟨f.coeff I₀, f.norm_le_one I₀⟩ : unitDiskSubring K) • π g = 0 := by
          rw [← map_smul, ← hf_eq, hf_ker]
        exact htf _ (π g) (fun h => hf0_ne (congr_arg Subtype.val h)) hsmul
      have hg_red : tateRed g ≠ 0 := by
        intro h0
        have hc0 := congr_arg (MvPolynomial.coeff I₀) h0
        rw [coeff_tateRed, MvPolynomial.coeff_zero] at hc0
        have hlt := (residueMk_eq_zero_iff _).mp hc0
        have h1 : g.coeff I₀ = 1 := inv_mul_cancel₀ hf0_ne
        change ‖g.coeff I₀‖ < 1 at hlt
        rw [h1, norm_one] at hlt
        exact lt_irrefl 1 hlt
      obtain ⟨c, s, hc, ρ, u, _, hdist⟩ := exists_distinguished g hg_red
      let eqv := shearEquiv (K := K) (r := m) c hc 1
      let π' : TateAlgebraO K (m + 1) →ₐ[unitDiskSubring K] R := π.comp eqv.symm.toAlgHom
      have hπ'_surj : Function.Surjective π' := hsurj.comp eqv.symm.surjective
      let g'' := algebraMap (unitDiskSubring K) (TateAlgebraO K (m + 1)) u * shearMap c hc 1 g
      have hg''_ker : π' g'' = 0 := by
        change π (eqv.symm (algebraMap _ _ u * eqv g)) = 0
        rw [map_mul, eqv.symm_apply_apply, map_mul, hg_ker, mul_zero]
      let π_sub_map : TateAlgebraO K m →ₐ[unitDiskSubring K] R := π'.comp embedInit
      let R' : Subalgebra (unitDiskSubring K) R := π_sub_map.range
      have hR'_nt : Nontrivial R' := ⟨⟨0, R'.zero_mem⟩, ⟨1, R'.one_mem⟩, fun h =>
        zero_ne_one (congr_arg Subtype.val h)⟩
      have hR'_tf : ∀ (a : unitDiskSubring K) (x : R'), a ≠ 0 → a • x = 0 → x = 0 :=
        fun a x ha hax => Subtype.ext (htf a x.1 ha (congr_arg Subtype.val hax))
      obtain ⟨r, φ', hr_le, hφ'_inj, q', gen', hgen'⟩ :=
        tate_noether_normalization (m := m) (R := R') π_sub_map.rangeRestrict
          (fun ⟨y, hy⟩ => by
            obtain ⟨a, ha⟩ := hy
            exact ⟨a, Subtype.ext ha⟩)
          hR'_tf
      let φ : TateAlgebraO K r →ₐ[unitDiskSubring K] R := R'.val.comp φ'
      refine ⟨r, φ, hr_le.trans (Nat.le_succ m), Subtype.val_injective.comp hφ'_inj,
        q' * s, fun idx => (gen' (finProdFinEquiv.symm idx).1 : R) *
          π' (tateX (Fin.last m)) ^ (finProdFinEquiv.symm idx).2.val, ?_⟩
      intro x
      obtain ⟨h, rfl⟩ := hπ'_surj x
      obtain ⟨Q, Rk, hdiv⟩ := weierstrass_div hdist h
      have hx : π' h = ∑ k : Fin s, π_sub_map (Rk k) * π' (tateX (Fin.last m)) ^ k.val := by
        conv_lhs => rw [hdiv]
        rw [map_add, map_mul, hg''_ker, mul_zero, zero_add, map_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [map_mul, map_pow]; rfl
      have hcoeff_each : ∀ k : Fin s, ∃ cs : Fin q' → TateAlgebraO K r,
          π_sub_map (Rk k) = ∑ i : Fin q', φ (cs i) * (gen' i : R) := fun k => by
        obtain ⟨cs, hcs⟩ := hgen' ⟨π_sub_map (Rk k), ⟨Rk k, rfl⟩⟩
        exact ⟨cs, by simpa [φ] using congr_arg Subtype.val hcs⟩
      choose cs hcs using hcoeff_each
      refine ⟨fun idx => cs (finProdFinEquiv.symm idx).2 (finProdFinEquiv.symm idx).1, ?_⟩
      rw [hx]
      simp_rw [hcs, Finset.sum_mul, mul_assoc]
      rw [Finset.sum_comm, ← Fintype.sum_prod_type']
      exact (Fintype.sum_equiv finProdFinEquiv.symm
        (fun idx => φ (cs (finProdFinEquiv.symm idx).2 (finProdFinEquiv.symm idx).1) *
          ((gen' (finProdFinEquiv.symm idx).1 : R) *
            π' (tateX (Fin.last m)) ^ (finProdFinEquiv.symm idx).2.val))
        (fun p => φ (cs p.2 p.1) * ((gen' p.1 : R) * π' (tateX (Fin.last m)) ^ p.2.val))
        (fun _ => rfl)).symm

end TateNoether

/-! ## Section 5: Dimension Bound `r ≤ d` and the Single Polynomial Lemma -/

section SinglePoly

/-- Pure `ℕ` degree-counting lemma: if `choose (D + a) a ≤ C * ((D + 1) * M + 1) ^ b` for all `D`,
with `0 < C` and `0 < M`, then `a ≤ b`. -/
private theorem le_of_choose_le_poly {a b C M : ℕ}
    (h : ∀ D : ℕ, (D + a).choose a ≤ C * ((D + 1) * M + 1) ^ b) : a ≤ b := by
  by_contra hlt
  have hba : b + 1 ≤ a := by omega
  have hdesc_ge : ∀ (D k : ℕ), (D + 1) ^ k ≤ (D + k).descFactorial k := by
    intro D k
    induction k with
    | zero => simp
    | succ m ih =>
      have hstep : (D + (m + 1)).descFactorial (m + 1) =
          (D + m + 1) * (D + m).descFactorial m := by
        rw [show D + (m + 1) = (D + m) + 1 by omega, Nat.succ_descFactorial_succ]
      rw [hstep, pow_succ']
      exact Nat.mul_le_mul (by omega) ih
  have hbound : ∀ D : ℕ, D + 1 ≤ C * a.factorial * (M + 1) ^ b := by
    intro D
    have h1 : (D + 1) ^ a ≤ a.factorial * (D + a).choose a := by
      rw [← Nat.descFactorial_eq_factorial_mul_choose]
      exact hdesc_ge D a
    have h2 : a.factorial * (D + a).choose a ≤
        a.factorial * (C * ((D + 1) * M + 1) ^ b) :=
      Nat.mul_le_mul_left _ (h D)
    have h3 : (D + 1) * M + 1 ≤ (D + 1) * (M + 1) := by
      have : 1 ≤ D + 1 := by omega
      nlinarith
    have h4 : a.factorial * (C * ((D + 1) * M + 1) ^ b) ≤
        (C * a.factorial * (M + 1) ^ b) * (D + 1) ^ b := by
      have hp : ((D + 1) * M + 1) ^ b ≤ ((D + 1) * (M + 1)) ^ b := Nat.pow_le_pow_left h3 b
      rw [mul_pow] at hp
      calc a.factorial * (C * ((D + 1) * M + 1) ^ b)
          ≤ a.factorial * (C * ((D + 1) ^ b * (M + 1) ^ b)) :=
            Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hp)
        _ = (C * a.factorial * (M + 1) ^ b) * (D + 1) ^ b := by ring
    have h5 : (D + 1) * (D + 1) ^ b ≤ (D + 1) ^ a := by
      have hpow : (D + 1) ^ (b + 1) ≤ (D + 1) ^ a :=
        Nat.pow_le_pow_right (by omega) hba
      rwa [pow_succ'] at hpow
    have h6 : (D + 1) * (D + 1) ^ b ≤ (C * a.factorial * (M + 1) ^ b) * (D + 1) ^ b :=
      h5.trans (h1.trans (h2.trans h4))
    exact Nat.le_of_mul_le_mul_right h6 (pow_pos (by omega) b)
  have hcontra := hbound (C * a.factorial * (M + 1) ^ b)
  omega

private noncomputable def degLe (r N : ℕ) : Finset (Fin r →₀ ℕ) :=
  (boxDeg r N).filter fun I => totalDeg I ≤ N

private theorem mem_degLe_iff {r N : ℕ} {I : Fin r →₀ ℕ} :
    I ∈ degLe r N ↔ totalDeg I ≤ N := by
  simp only [degLe, Finset.mem_filter, and_iff_right_iff_imp]
  exact mem_boxDeg_of_totalDeg_le

private theorem card_boxDeg (r B : ℕ) : (boxDeg r B).card = (B + 1) ^ r := by
  unfold boxDeg
  rw [Finset.card_image_of_injective _ Finsupp.equivFunOnFinite.symm.injective,
    Fintype.card_piFinset]
  simp

private theorem sum_choose_range (r N : ℕ) :
    ∑ m ∈ Finset.range (N + 1), (m + r).choose r = (N + r + 1).choose (r + 1) := by
  induction N with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, ih, show k + 1 + r + 1 = (k + r + 1) + 1 by omega,
      Nat.choose_succ_succ (k + r + 1) r, add_comm, show k + 1 + r = k + r + 1 by omega]

private theorem totalDeg_snocFinsupp {r : ℕ} (J : Fin r →₀ ℕ) (k : ℕ) :
    totalDeg (snocFinsupp J k) = totalDeg J + k := by
  simp only [totalDeg, Fin.sum_univ_castSucc, snocFinsupp_last]
  congr 1
  refine Finset.sum_congr rfl fun i _ => by simp [snocFinsupp]

private theorem card_degLe (r N : ℕ) : (degLe r N).card = (N + r).choose r := by
  induction r generalizing N with
  | zero =>
    have h1 : degLe 0 N = {0} := by
      ext I; simp only [mem_degLe_iff, Finset.mem_singleton]
      exact ⟨fun _ => Subsingleton.elim I 0, fun h => by subst h; simp [totalDeg_zero]⟩
    rw [h1, Finset.card_singleton, Nat.choose_zero_right]
  | succ r ih =>
    have hbij : (degLe (r + 1) N).card =
        ∑ k ∈ Finset.range (N + 1), (degLe r (N - k)).card := by
      rw [← Finset.card_sigma]
      refine Finset.card_bij (fun I _ => ⟨I (Fin.last r), initFinsupp I⟩) ?_ ?_ ?_
      · intro I hI
        rw [mem_degLe_iff] at hI
        have hsum : totalDeg (initFinsupp I) + I (Fin.last r) = totalDeg I := by
          simp only [totalDeg, Fin.sum_univ_castSucc, initFinsupp]; rfl
        rw [Finset.mem_sigma, Finset.mem_range, mem_degLe_iff]
        dsimp only
        exact ⟨by omega, by omega⟩
      · intro I₁ _ I₂ _ h
        have hlast : I₁ (Fin.last r) = I₂ (Fin.last r) := congr_arg Sigma.fst h
        have hinit : initFinsupp I₁ = initFinsupp I₂ := by
          simpa using congr_arg Sigma.snd h
        rw [← snocFinsupp_init_last I₁, ← snocFinsupp_init_last I₂, hinit, hlast]
      · rintro ⟨k, J⟩ h
        rw [Finset.mem_sigma, Finset.mem_range, mem_degLe_iff] at h
        dsimp only at h
        refine ⟨snocFinsupp J k, ?_, ?_⟩
        · rw [mem_degLe_iff, totalDeg_snocFinsupp]
          omega
        · refine Sigma.ext (snocFinsupp_last J k) ?_
          simpa using initFinsupp_snoc J k
    rw [hbij]
    simp_rw [ih]
    have hrev : ∑ k ∈ Finset.range (N + 1), (N - k + r).choose r =
        ∑ m ∈ Finset.range (N + 1), (m + r).choose r := by
      refine Finset.sum_bij (fun k _ => N - k) ?_ ?_ ?_ ?_
      · intro k hk; rw [Finset.mem_range] at hk ⊢; omega
      · intro k₁ hk₁ k₂ hk₂ h; rw [Finset.mem_range] at hk₁ hk₂; omega
      · intro m hm; rw [Finset.mem_range] at hm
        exact ⟨N - m, Finset.mem_range.mpr (by omega), by omega⟩
      · intro _ _; rfl
    rw [hrev, sum_choose_range, add_assoc]

private theorem card_le_of_linearIndependent_in_span {F : Type*} [Field F]
    {V : Type*} [AddCommGroup V] [Module F V] {α β : Type*} [Fintype α] [Fintype β]
    {u : α → V} {v : β → V} (hu : LinearIndependent F u)
    (hspan : ∀ a, u a ∈ Submodule.span F (Set.range v)) :
    Fintype.card α ≤ Fintype.card β := by
  classical
  let s : Finset V := Finset.univ.image v
  let W : Submodule F V := Submodule.span F (s : Set V)
  have hmem : ∀ a, u a ∈ W := fun a => by
    change u a ∈ Submodule.span F (s : Set V)
    have : Set.range v = (s : Set V) := by ext x; simp [s]
    rw [← this]; exact hspan a
  let u' : α → W := fun a => ⟨u a, hmem a⟩
  have hu' : LinearIndependent F u' := LinearIndependent.of_comp W.subtype hu
  have hfin : Module.Finite F W := Module.Finite.span_of_finite F s.finite_toSet
  have h1 : Fintype.card α ≤ Module.finrank F W := hu'.fintype_card_le_finrank
  have h2 : Module.finrank F W ≤ s.card := by
    simpa [W] using finrank_span_le_card (s : Set V)
  exact h1.trans (h2.trans (Finset.card_image_le.trans (by simp)))

/-- Canonical embedding of polynomials `O[T_0,...,T_{r-1}]` into `O⟨T_0,...,T_{r-1}⟩`. -/
private noncomputable def polyToTate {K : Type u} [NormedField K] [IsUltrametricDist K] {r : ℕ} :
    MvPolynomial (Fin r) (unitDiskSubring K) →ₐ[unitDiskSubring K] TateAlgebraO K r where
  toFun p :=
    { coeff := fun I => (MvPolynomial.coeff I p).1
      norm_le_one := fun I => (MvPolynomial.coeff I p).2
      tendsto_zero := by
        rw [Metric.tendsto_nhds]
        intro ε hε
        rw [Filter.eventually_cofinite]
        refine p.support.finite_toSet.subset ?_
        intro I hI
        by_contra hnot
        have h0 : MvPolynomial.coeff I p = 0 := MvPolynomial.notMem_support_iff.mp hnot
        have hI' : ¬ ‖(MvPolynomial.coeff I p).1‖ < ε := by
          simpa [Real.dist_eq, abs_of_nonneg (norm_nonneg _)] using hI
        apply hI'; rw [h0]; simpa using hε }
  map_one' := tate_ext fun I => by
    change (MvPolynomial.coeff I (1 : MvPolynomial (Fin r) (unitDiskSubring K))).1 =
      if I = 0 then 1 else 0
    rw [MvPolynomial.coeff_one]
    by_cases hI : I = 0 <;> simp [hI, eq_comm]
  map_mul' p q := tate_ext fun I => by
    change (MvPolynomial.coeff I (p * q)).1 =
      ∑ a ∈ Finset.HasAntidiagonal.antidiagonal I,
        (MvPolynomial.coeff a.1 p).1 * (MvPolynomial.coeff a.2 q).1
    rw [MvPolynomial.coeff_mul, AddSubmonoidClass.coe_finsetSum]
    simp
  map_zero' := tate_ext fun I => by
    change (MvPolynomial.coeff I (0 : MvPolynomial (Fin r) (unitDiskSubring K))).1 = 0
    simp
  map_add' p q := tate_ext fun I => by
    change (MvPolynomial.coeff I (p + q)).1 =
      (MvPolynomial.coeff I p).1 + (MvPolynomial.coeff I q).1
    simp
  commutes' c := tate_ext fun I => by
    change (MvPolynomial.coeff I (MvPolynomial.C c)).1 = if I = 0 then (c : K) else 0
    rw [MvPolynomial.coeff_C]
    by_cases hI : I = 0 <;> simp [hI, eq_comm]

private theorem polyToTate_X {K : Type u} [NormedField K] [IsUltrametricDist K] {r : ℕ}
    (i : Fin r) : polyToTate (K := K) (MvPolynomial.X i) = tateX i := by
  refine tate_ext fun I => ?_
  change (MvPolynomial.coeff I (MvPolynomial.X i : MvPolynomial (Fin r) (unitDiskSubring K))).1 =
    if I = Finsupp.single i 1 then 1 else 0
  rw [MvPolynomial.coeff_X]
  by_cases h : I = Finsupp.single i 1 <;> simp [h, eq_comm]

private noncomputable def truncBox {K : Type u} [NormedField K] [IsUltrametricDist K] {r : ℕ}
    (M : ℕ) (f : TateAlgebraO K r) : MvPolynomial (Fin r) (unitDiskSubring K) :=
  ∑ I ∈ boxDeg r M, MvPolynomial.monomial I ⟨f.coeff I, f.norm_le_one I⟩

private theorem coeff_polyToTate_truncBox {K : Type u} [NormedField K] [IsUltrametricDist K]
    {r : ℕ} (M : ℕ) (f : TateAlgebraO K r) (I : Fin r →₀ ℕ) :
    (polyToTate (truncBox M f)).coeff I = if I ∈ boxDeg r M then f.coeff I else 0 := by
  change (MvPolynomial.coeff I (∑ J ∈ boxDeg r M,
      MvPolynomial.monomial J (⟨f.coeff J, f.norm_le_one J⟩ : unitDiskSubring K))).1 = _
  rw [MvPolynomial.coeff_sum]
  simp_rw [MvPolynomial.coeff_monomial]
  by_cases hI : I ∈ boxDeg r M
  · rw [if_pos hI, Finset.sum_eq_single I]
    · simp
    · intro J _ hJ; simp [hJ]
    · intro hnot; exact absurd hI hnot
  · rw [if_neg hI]
    have h0 : ∑ J ∈ boxDeg r M,
        (if J = I then (⟨f.coeff J, f.norm_le_one J⟩ : unitDiskSubring K) else 0) = 0 :=
      Finset.sum_eq_zero fun J hJ => by
        rw [if_neg]; intro heq; subst heq; exact hI hJ
    rw [h0]; rfl

private theorem exists_truncBox_norm_le {K : Type u} [NormedField K] [IsUltrametricDist K]
    {r : ℕ} (f : TateAlgebraO K r) {ε : ℝ} (hε : 0 < ε) :
    ∃ M₀ : ℕ, ∀ M ≥ M₀, ∀ I : Fin r →₀ ℕ, ‖(f - polyToTate (truncBox M f)).coeff I‖ ≤ ε := by
  classical
  have hfin : {I : Fin r →₀ ℕ | ¬ ‖f.coeff I‖ < ε}.Finite := by
    have := f.tendsto_zero.eventually (Iio_mem_nhds hε)
    rw [Filter.eventually_cofinite] at this
    simpa [Real.dist_eq, abs_of_nonneg (norm_nonneg _)] using this
  refine ⟨hfin.toFinset.sup totalDeg, fun M hM I => ?_⟩
  rw [tate_coeff_sub, coeff_polyToTate_truncBox]
  by_cases hI : I ∈ boxDeg r M
  · rw [if_pos hI, sub_self, norm_zero]; exact hε.le
  · rw [if_neg hI, sub_zero]
    have hnot : I ∉ hfin.toFinset := fun hmem => by
      apply hI
      exact mem_boxDeg_of_totalDeg_le ((Finset.le_sup (f := totalDeg) hmem).trans hM)
    exact le_of_lt (by simpa using hnot)

/-- Polynomial shift `T_i ↦ T_i + s₀ i`. -/
private noncomputable def shiftPoly {R : Type u} [CommRing R] {r : ℕ} (s₀ : Fin r → R) :
    MvPolynomial (Fin r) R →ₐ[R] MvPolynomial (Fin r) R :=
  MvPolynomial.aeval fun i => MvPolynomial.X i + MvPolynomial.C (s₀ i)

private noncomputable def shiftCoeff {R : Type u} [CommRing R] {r : ℕ} (s₀ : Fin r → R)
    (I J : Fin r →₀ ℕ) : R :=
  MvPolynomial.coeff J (shiftPoly s₀ (MvPolynomial.monomial I 1))

private theorem shiftPoly_comp {R : Type u} [CommRing R] {r : ℕ} (s₁ s₂ : Fin r → R) :
    (shiftPoly s₁).comp (shiftPoly s₂) = shiftPoly (s₁ + s₂) := by
  apply MvPolynomial.algHom_ext
  intro i
  simp only [AlgHom.comp_apply, shiftPoly, MvPolynomial.aeval_X, map_add, MvPolynomial.aeval_C,
    Pi.add_apply]
  rw [← MvPolynomial.C_eq_algebraMap]
  ring

private theorem shiftPoly_zero {R : Type u} [CommRing R] {r : ℕ} :
    shiftPoly (R := R) (r := r) 0 = AlgHom.id R _ := by
  apply MvPolynomial.algHom_ext
  intro i; simp [shiftPoly]

private theorem shiftCoeff_eq {R : Type u} [CommRing R] {r : ℕ} (s₀ : Fin r → R)
    (I J : Fin r →₀ ℕ) :
    shiftCoeff s₀ I J =
      if ∀ i : Fin r, J i ≤ I i
      then ∏ i : Fin r, ((I i).choose (J i) : R) * (s₀ i) ^ (I i - J i)
      else 0 := by
  have hmon : shiftPoly s₀ (MvPolynomial.monomial I (1 : R)) =
      ∑ f ∈ Fintype.piFinset (fun i : Fin r => Finset.range (I i + 1)),
        MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm f)
          (∏ i : Fin r, ((I i).choose (f i) : R) * (s₀ i) ^ (I i - f i)) := by
    have hm : MvPolynomial.monomial I (1 : R) = ∏ i : Fin r, MvPolynomial.X i ^ (I i) := by
      rw [MvPolynomial.monomial_eq, map_one, one_mul,
        Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
    rw [hm, map_prod]
    have hfac : ∀ i : Fin r, shiftPoly s₀ (MvPolynomial.X i ^ (I i)) =
        ∑ k ∈ Finset.range (I i + 1),
          MvPolynomial.monomial (Finsupp.single i k)
            (((I i).choose k : R) * (s₀ i) ^ (I i - k)) := fun i => by
      rw [map_pow]
      have hXi : shiftPoly s₀ (MvPolynomial.X i) = MvPolynomial.X i + MvPolynomial.C (s₀ i) := by
        simp [shiftPoly]
      rw [hXi, add_pow]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [MvPolynomial.monomial_eq,
        Finsupp.prod_single_index (h := fun n e => MvPolynomial.X n ^ e) (pow_zero _),
        map_mul, map_natCast, map_pow]
      ring
    simp_rw [hfac]
    rw [Finset.prod_sum]
    refine Finset.sum_bij (fun p _ i => p i (Finset.mem_univ i)) ?_ ?_ ?_ ?_
    · intro p hp
      rw [Fintype.mem_piFinset]
      intro i; exact Finset.mem_pi.mp hp i (Finset.mem_univ i)
    · intro p₁ _ p₂ _ h; funext i _; exact congr_fun h i
    · intro f hf
      exact ⟨fun i _ => f i, Finset.mem_pi.mpr fun i _ => Fintype.mem_piFinset.mp hf i, rfl⟩
    · intro p _
      rw [Finset.prod_attach Finset.univ (fun i =>
        MvPolynomial.monomial (Finsupp.single i (p i (Finset.mem_univ i)))
          (((I i).choose (p i (Finset.mem_univ i)) : R) *
            (s₀ i) ^ (I i - p i (Finset.mem_univ i))))]
      have hprod_mon : ∀ (t : Finset (Fin r)) (e : Fin r → Fin r →₀ ℕ) (a : Fin r → R),
          ∏ x ∈ t, MvPolynomial.monomial (e x) (a x) =
            MvPolynomial.monomial (∑ x ∈ t, e x) (∏ x ∈ t, a x) := by
        intro t e a
        classical
        refine Finset.induction_on t (by simp [MvPolynomial.monomial_zero']) ?_
        intro x s hx ihs
        rw [Finset.prod_insert hx, ihs, MvPolynomial.monomial_mul, Finset.sum_insert hx,
          Finset.prod_insert hx]
      rw [hprod_mon]
      refine congrArg (fun e => MvPolynomial.monomial e _) ?_
      ext i
      rw [Finsupp.finsetSum_apply, Finset.sum_eq_single i]
      · simp
      · intro j _ hj; exact Finsupp.single_eq_of_ne (Ne.symm hj)
      · intro hnot; exact absurd (Finset.mem_univ i) hnot
  unfold shiftCoeff
  rw [hmon, MvPolynomial.coeff_sum]
  simp_rw [MvPolynomial.coeff_monomial]
  split_ifs with hle
  · rw [Finset.sum_eq_single (fun i => J i)]
    · rw [if_pos]; ext i; simp
    · intro f _ hne
      rw [if_neg]; intro heq; apply hne; funext i
      simpa using congr_arg (fun a : Fin r →₀ ℕ => a i) heq
    · intro hnot; exfalso; apply hnot
      rw [Fintype.mem_piFinset]
      intro i; exact Finset.mem_range.mpr (Nat.lt_succ_of_le (hle i))
  · refine Finset.sum_eq_zero fun f hf => ?_
    rw [if_neg]; intro heq; apply hle; intro i
    have hfi : f i = J i := by simpa using congr_arg (fun a : Fin r →₀ ℕ => a i) heq
    rw [← hfi]
    exact Nat.lt_succ_iff.mp (Finset.mem_range.mp (Fintype.mem_piFinset.mp hf i))

private theorem norm_shiftCoeff_le_one {K : Type u} [NormedField K] [IsUltrametricDist K] {r : ℕ}
    (s₀ : Fin r → unitDiskSubring K) (I J : Fin r →₀ ℕ) :
    ‖shiftCoeff (fun i => (s₀ i : K)) I J‖ ≤ 1 := by
  rw [shiftCoeff_eq]
  split_ifs
  · rw [norm_prod]
    refine Finset.prod_le_one (fun _ _ => norm_nonneg _) fun i _ => ?_
    rw [norm_mul, norm_pow]
    exact mul_le_one₀ (norm_natCast_le_one _) (pow_nonneg (norm_nonneg _) _)
      (pow_le_one₀ (norm_nonneg _) (s₀ i).2)
  · simp

private theorem shiftCoeff_zero_right {R : Type u} [CommRing R] {r : ℕ} (s₀ : Fin r → R)
    (I : Fin r →₀ ℕ) :
    shiftCoeff s₀ I 0 = ∏ i : Fin r, (s₀ i) ^ (I i) := by
  simp [shiftCoeff_eq]

private theorem shiftMap_summable {K : Type u} [NormedField K] [IsUltrametricDist K]
    [CompleteSpace K] {r : ℕ} (s₀ : Fin r → unitDiskSubring K)
    (f : TateAlgebraO K r) (J : Fin r →₀ ℕ) :
    Summable (fun I : Fin r →₀ ℕ => f.coeff I * shiftCoeff (fun i => (s₀ i : K)) I J) := by
  refine summable_of_tendsto_cofinite_zero ?_
  refine squeeze_zero (fun _ => norm_nonneg _) (fun I => ?_) f.tendsto_zero
  rw [norm_mul]
  exact mul_le_of_le_one_right (norm_nonneg _) (norm_shiftCoeff_le_one s₀ I J)

private noncomputable def shiftMapFun {K : Type u} [NormedField K] [IsUltrametricDist K]
    [CompleteSpace K] {r : ℕ} (s₀ : Fin r → unitDiskSubring K) (f : TateAlgebraO K r) :
    TateAlgebraO K r where
  coeff J := ∑' I : Fin r →₀ ℕ, f.coeff I * shiftCoeff (fun i => (s₀ i : K)) I J
  norm_le_one J :=
    norm_tsum_le_of_forall_le (shiftMap_summable s₀ f J) zero_le_one fun I => by
      rw [norm_mul]
      exact mul_le_one₀ (f.norm_le_one I) (norm_nonneg _) (norm_shiftCoeff_le_one s₀ I J)
  tendsto_zero := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    have hε2 : (0 : ℝ) < ε / 2 := half_pos hε
    classical
    have hfin : {I : Fin r →₀ ℕ | ¬ ‖f.coeff I‖ < ε / 2}.Finite := by
      have := f.tendsto_zero.eventually (Iio_mem_nhds hε2)
      rw [Filter.eventually_cofinite] at this
      simpa [Real.dist_eq, abs_of_nonneg (norm_nonneg _)] using this
    let B : ℕ := hfin.toFinset.sup totalDeg
    rw [Filter.eventually_cofinite]
    refine (boxDeg r B).finite_toSet.subset ?_
    intro J hJ
    have hJ' : ¬ ‖∑' I, f.coeff I * shiftCoeff (fun i => (s₀ i : K)) I J‖ < ε := by
      simpa [Real.dist_eq, abs_of_nonneg (norm_nonneg _)] using hJ
    by_contra hnot
    apply hJ'
    have hle : ∀ I : Fin r →₀ ℕ, ‖f.coeff I * shiftCoeff (fun i => (s₀ i : K)) I J‖ ≤ ε / 2 := by
      intro I
      by_cases hI : I ∈ hfin.toFinset
      · have hsc0 : shiftCoeff (fun i => (s₀ i : K)) I J = 0 := by
          rw [shiftCoeff_eq, if_neg]
          intro hle_i
          apply hnot
          refine Finset.mem_coe.mpr (mem_boxDeg_iff.mpr fun i => ?_)
          exact (hle_i i).trans ((apply_le_totalDeg I i).trans
            (Finset.le_sup (f := totalDeg) hI))
        rw [hsc0, mul_zero, norm_zero]; exact hε2.le
      · have hlt : ‖f.coeff I‖ < ε / 2 := by simpa using hI
        rw [norm_mul]
        exact (mul_le_of_le_one_right (norm_nonneg _) (norm_shiftCoeff_le_one s₀ I J)).trans hlt.le
    exact (norm_tsum_le_of_forall_le (shiftMap_summable s₀ f J) hε2.le hle).trans_lt
      (half_lt_self hε)

private theorem norm_shiftMapFun_le {K : Type u} [NormedField K] [IsUltrametricDist K]
    [CompleteSpace K] {r : ℕ} (s₀ : Fin r → unitDiskSubring K) (f : TateAlgebraO K r)
    {C : ℝ} (hC : 0 ≤ C) (hf : ∀ I, ‖f.coeff I‖ ≤ C) (J : Fin r →₀ ℕ) :
    ‖(shiftMapFun s₀ f).coeff J‖ ≤ C :=
  norm_tsum_le_of_forall_le (shiftMap_summable s₀ f J) hC fun I => by
    rw [norm_mul]
    exact (mul_le_of_le_one_right (norm_nonneg _) (norm_shiftCoeff_le_one s₀ I J)).trans (hf I)

private theorem shiftMapFun_add {K : Type u} [NormedField K] [IsUltrametricDist K]
    [CompleteSpace K] {r : ℕ} (s₀ : Fin r → unitDiskSubring K) (f g : TateAlgebraO K r) :
    shiftMapFun s₀ (f + g) = shiftMapFun s₀ f + shiftMapFun s₀ g := by
  refine tate_ext fun J => ?_
  change ∑' I, (f.coeff I + g.coeff I) * shiftCoeff (fun i => (s₀ i : K)) I J =
    (∑' I, f.coeff I * shiftCoeff (fun i => (s₀ i : K)) I J) +
    (∑' I, g.coeff I * shiftCoeff (fun i => (s₀ i : K)) I J)
  simp_rw [add_mul]
  exact (shiftMap_summable s₀ f J).tsum_add (shiftMap_summable s₀ g J)

private theorem shiftMapFun_neg {K : Type u} [NormedField K] [IsUltrametricDist K]
    [CompleteSpace K] {r : ℕ} (s₀ : Fin r → unitDiskSubring K) (f : TateAlgebraO K r) :
    shiftMapFun s₀ (-f) = -shiftMapFun s₀ f := by
  refine tate_ext fun J => ?_
  change ∑' I, (-f.coeff I) * shiftCoeff (fun i => (s₀ i : K)) I J =
    -(∑' I, f.coeff I * shiftCoeff (fun i => (s₀ i : K)) I J)
  simp_rw [neg_mul, tsum_neg]

private theorem shiftMapFun_sub {K : Type u} [NormedField K] [IsUltrametricDist K]
    [CompleteSpace K] {r : ℕ} (s₀ : Fin r → unitDiskSubring K) (f g : TateAlgebraO K r) :
    shiftMapFun s₀ (f - g) = shiftMapFun s₀ f - shiftMapFun s₀ g := by
  rw [sub_eq_add_neg, shiftMapFun_add, shiftMapFun_neg, ← sub_eq_add_neg]

private theorem shiftMapFun_polyToTate {K : Type u} [NormedField K] [IsUltrametricDist K]
    [CompleteSpace K] {r : ℕ} (s₀ : Fin r → unitDiskSubring K)
    (p : MvPolynomial (Fin r) (unitDiskSubring K)) :
    shiftMapFun s₀ (polyToTate p) = polyToTate (shiftPoly s₀ p) := by
  refine tate_ext fun J => ?_
  change ∑' I : Fin r →₀ ℕ, (MvPolynomial.coeff I p).1 * shiftCoeff (fun i => (s₀ i : K)) I J =
    (MvPolynomial.coeff J (shiftPoly s₀ p)).1
  rw [tsum_eq_sum (s := p.support) (fun I hI => by
    rw [MvPolynomial.notMem_support_iff.mp hI]; simp)]
  conv_rhs => rw [p.as_sum]
  rw [map_sum, MvPolynomial.coeff_sum, AddSubmonoidClass.coe_finsetSum]
  refine Finset.sum_congr rfl fun I _ => ?_
  have hm : MvPolynomial.monomial I (MvPolynomial.coeff I p) =
      MvPolynomial.C (MvPolynomial.coeff I p) * MvPolynomial.monomial I 1 := by
    rw [MvPolynomial.C_mul_monomial, mul_one]
  rw [hm, map_mul, shiftPoly, MvPolynomial.aeval_C, ← MvPolynomial.C_eq_algebraMap,
    MvPolynomial.coeff_C_mul]
  change (MvPolynomial.coeff I p).1 * shiftCoeff (fun i => (s₀ i : K)) I J =
    (MvPolynomial.coeff I p).1 * (shiftCoeff (R := unitDiskSubring K) s₀ I J).1
  congr 1
  simp only [shiftCoeff_eq]
  split_ifs
  · simp
  · rfl

private theorem norm_tate_mul_le_left {K : Type u} [NormedField K] [IsUltrametricDist K] {r : ℕ}
    (f g : TateAlgebraO K r) {C : ℝ} (hC : 0 ≤ C) (hf : ∀ I, ‖f.coeff I‖ ≤ C) (J : Fin r →₀ ℕ) :
    ‖(f * g).coeff J‖ ≤ C := by
  rw [tate_coeff_mul]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg hC fun p _ => ?_
  rw [norm_mul]
  exact (mul_le_of_le_one_right (norm_nonneg _) (g.norm_le_one p.2)).trans (hf p.1)

private noncomputable def shiftMap {K : Type u} [NormedField K] [IsUltrametricDist K]
    [CompleteSpace K] {r : ℕ} (s₀ : Fin r → unitDiskSubring K) :
    TateAlgebraO K r →ₐ[unitDiskSubring K] TateAlgebraO K r where
  toFun := shiftMapFun s₀
  map_one' := by
    have h1 := shiftMapFun_polyToTate s₀ (1 : MvPolynomial (Fin r) (unitDiskSubring K))
    simpa only [map_one] using h1
  map_mul' f g := by
    refine tate_ext fun J => ?_
    suffices h0 : ‖(shiftMapFun s₀ (f * g) - shiftMapFun s₀ f * shiftMapFun s₀ g).coeff J‖ = 0 by
      have := norm_eq_zero.mp h0
      rw [tate_coeff_sub] at this
      exact sub_eq_zero.mp this
    refine le_antisymm ?_ (norm_nonneg _)
    refine le_of_forall_pos_le_add fun ε hε => ?_
    rw [zero_add]
    obtain ⟨Mf, hMf⟩ := exists_truncBox_norm_le f hε
    obtain ⟨Mg, hMg⟩ := exists_truncBox_norm_le g hε
    let M := max Mf Mg
    let pf := truncBox M f
    let pg := truncBox M g
    let fM := polyToTate pf
    let gM := polyToTate pg
    have hfM : ∀ I, ‖(f - fM).coeff I‖ ≤ ε := hMf M (le_max_left _ _)
    have hgM : ∀ I, ‖(g - gM).coeff I‖ ≤ ε := hMg M (le_max_right _ _)
    have hpoly_eq : shiftMapFun s₀ (fM * gM) = shiftMapFun s₀ fM * shiftMapFun s₀ gM := by
      change shiftMapFun s₀ (polyToTate pf * polyToTate pg) =
        shiftMapFun s₀ (polyToTate pf) * shiftMapFun s₀ (polyToTate pg)
      rw [← map_mul, shiftMapFun_polyToTate, shiftMapFun_polyToTate, shiftMapFun_polyToTate,
        map_mul, map_mul]
    have hfg_diff : ∀ I, ‖(f * g - fM * gM).coeff I‖ ≤ ε := fun I => by
      have : f * g - fM * gM = (f - fM) * g + fM * (g - gM) := by ring
      rw [this, tate_coeff_add]
      refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_)
      · exact norm_tate_mul_le_left (f - fM) g hε.le hfM I
      · rw [mul_comm]; exact norm_tate_mul_le_left (g - gM) fM hε.le hgM I
    have h1 : ‖(shiftMapFun s₀ (f * g) - shiftMapFun s₀ (fM * gM)).coeff J‖ ≤ ε := by
      rw [← shiftMapFun_sub]
      exact norm_shiftMapFun_le s₀ _ hε.le hfg_diff J
    have h2 : ‖(shiftMapFun s₀ fM * shiftMapFun s₀ gM -
        shiftMapFun s₀ f * shiftMapFun s₀ g).coeff J‖ ≤ ε := by
      have : shiftMapFun s₀ fM * shiftMapFun s₀ gM - shiftMapFun s₀ f * shiftMapFun s₀ g =
          -(shiftMapFun s₀ (f - fM) * shiftMapFun s₀ g) -
            shiftMapFun s₀ fM * shiftMapFun s₀ (g - gM) := by
        rw [shiftMapFun_sub, shiftMapFun_sub]; ring
      rw [this, tate_coeff_sub, tate_coeff_neg, sub_eq_add_neg]
      refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_)
      · rw [norm_neg]
        exact norm_tate_mul_le_left _ _ hε.le (norm_shiftMapFun_le s₀ _ hε.le hfM) J
      · rw [norm_neg, mul_comm]
        exact norm_tate_mul_le_left _ _ hε.le (norm_shiftMapFun_le s₀ _ hε.le hgM) J
    have hsplit : shiftMapFun s₀ (f * g) - shiftMapFun s₀ f * shiftMapFun s₀ g =
        (shiftMapFun s₀ (f * g) - shiftMapFun s₀ (fM * gM)) +
        (shiftMapFun s₀ fM * shiftMapFun s₀ gM - shiftMapFun s₀ f * shiftMapFun s₀ g) := by
      rw [hpoly_eq]; ring
    rw [hsplit, tate_coeff_add]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le h1 h2)
  map_zero' := by
    have h0 := shiftMapFun_polyToTate s₀ (0 : MvPolynomial (Fin r) (unitDiskSubring K))
    simpa only [map_zero] using h0
  map_add' := shiftMapFun_add s₀
  commutes' c := by
    have hc := shiftMapFun_polyToTate s₀
      (MvPolynomial.C c : MvPolynomial (Fin r) (unitDiskSubring K))
    simpa [shiftPoly, polyToTate.commutes] using hc

private theorem shiftMap_comp {K : Type u} [NormedField K] [IsUltrametricDist K]
    [CompleteSpace K] {r : ℕ} (s₁ s₂ : Fin r → unitDiskSubring K) :
    (shiftMap (K := K) s₁).comp (shiftMap s₂) = shiftMap (s₁ + s₂) := by
  refine AlgHom.ext fun f => tate_ext fun J => ?_
  suffices h0 : ‖(shiftMap s₁ (shiftMap s₂ f) - shiftMap (s₁ + s₂) f).coeff J‖ = 0 by
    have := norm_eq_zero.mp h0
    rw [tate_coeff_sub] at this
    exact sub_eq_zero.mp this
  refine le_antisymm ?_ (norm_nonneg _)
  refine le_of_forall_pos_le_add fun ε hε => ?_
  rw [zero_add]
  obtain ⟨M, hM⟩ := exists_truncBox_norm_le f hε
  let pf := truncBox M f
  let fM := polyToTate pf
  have hfM : ∀ I, ‖(f - fM).coeff I‖ ≤ ε := hM M le_rfl
  have hpoly : shiftMap s₁ (shiftMap s₂ fM) = shiftMap (s₁ + s₂) fM := by
    change shiftMapFun s₁ (shiftMapFun s₂ (polyToTate pf)) = shiftMapFun (s₁ + s₂) (polyToTate pf)
    rw [shiftMapFun_polyToTate, shiftMapFun_polyToTate, shiftMapFun_polyToTate]
    have := AlgHom.congr_fun (shiftPoly_comp s₁ s₂) pf
    simpa [AlgHom.comp_apply] using congr_arg polyToTate this
  have hsplit : shiftMap s₁ (shiftMap s₂ f) - shiftMap (s₁ + s₂) f =
      shiftMap s₁ (shiftMap s₂ (f - fM)) - shiftMap (s₁ + s₂) (f - fM) := by
    rw [map_sub, map_sub, map_sub, hpoly]; ring
  rw [hsplit, tate_coeff_sub, sub_eq_add_neg]
  refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_)
  · exact norm_shiftMapFun_le s₁ _ hε.le (norm_shiftMapFun_le s₂ _ hε.le hfM) J
  · rw [norm_neg]
    exact norm_shiftMapFun_le (s₁ + s₂) _ hε.le hfM J

private theorem shiftMap_zero {K : Type u} [NormedField K] [IsUltrametricDist K]
    [CompleteSpace K] {r : ℕ} :
    shiftMap (K := K) (r := r) 0 = AlgHom.id (unitDiskSubring K) _ := by
  refine AlgHom.ext fun f => tate_ext fun J => ?_
  change ∑' I, f.coeff I * shiftCoeff (fun _ : Fin r => (0 : K)) I J = f.coeff J
  have hsc : ∀ I, shiftCoeff (fun _ : Fin r => (0 : K)) I J = if I = J then 1 else 0 := fun I => by
    unfold shiftCoeff
    have hz : shiftPoly (fun _ : Fin r => (0 : K)) = AlgHom.id K _ := shiftPoly_zero
    rw [hz, AlgHom.id_apply, MvPolynomial.coeff_monomial]
  simp_rw [hsc]
  rw [tsum_eq_single J]
  · simp
  · intro I hI; simp [hI]

private noncomputable def shiftEquiv {K : Type u} [NormedField K] [IsUltrametricDist K]
    [CompleteSpace K] {r : ℕ} (s₀ : Fin r → unitDiskSubring K) :
    TateAlgebraO K r ≃ₐ[unitDiskSubring K] TateAlgebraO K r :=
  AlgEquiv.ofAlgHom (shiftMap s₀) (shiftMap (-s₀))
    (by rw [shiftMap_comp, add_neg_cancel, shiftMap_zero])
    (by rw [shiftMap_comp, neg_add_cancel, shiftMap_zero])

private theorem shiftMap_coeff_zero {K : Type u} [NormedField K] [IsUltrametricDist K]
    [CompleteSpace K] {r : ℕ} (s₀ : Fin r → unitDiskSubring K) (f : TateAlgebraO K r) :
    (shiftMap s₀ f).coeff 0 = tateEval f (fun i => (s₀ i : K)) := by
  change ∑' I, f.coeff I * shiftCoeff (fun i => (s₀ i : K)) I 0 =
    ∑' I, f.coeff I * ∏ i : Fin r, (s₀ i : K) ^ (I i)
  refine tsum_congr fun I => by rw [shiftCoeff_zero_right]

/-- Monomial `∏ i, tateX i ^ (α i)` in `O⟨T_0,...,T_{r-1}⟩`. -/
private noncomputable def tateMonomial {K : Type u} [NormedField K] [IsUltrametricDist K]
    {r : ℕ} (α : Fin r →₀ ℕ) : TateAlgebraO K r :=
  polyToTate (MvPolynomial.monomial α 1)

private theorem coeff_tateMonomial {K : Type u} [NormedField K] [IsUltrametricDist K] {r : ℕ}
    (α J : Fin r →₀ ℕ) :
    (tateMonomial (K := K) α).coeff J = if J = α then 1 else 0 := by
  change (MvPolynomial.coeff J (MvPolynomial.monomial α (1 : unitDiskSubring K))).1 = _
  rw [MvPolynomial.coeff_monomial]
  by_cases h : α = J <;> simp [h, eq_comm]

private theorem coeff_tateMonomial_mul {K : Type u} [NormedField K] [IsUltrametricDist K] {r : ℕ}
    (α : Fin r →₀ ℕ) (f : TateAlgebraO K r) (J : Fin r →₀ ℕ) :
    (tateMonomial α * f).coeff J =
      if ∀ i : Fin r, α i ≤ J i then f.coeff (J - α) else 0 := by
  rw [tate_coeff_mul]
  by_cases hle : ∀ i : Fin r, α i ≤ J i
  · rw [if_pos hle, Finset.sum_eq_single (α, J - α)]
    · rw [coeff_tateMonomial, if_pos rfl, one_mul]
    · intro p hp hne
      rw [mem_antidiag_iff] at hp
      rw [coeff_tateMonomial]
      split_ifs with h1
      · exfalso; apply hne
        refine Prod.ext h1 ?_
        ext i
        have := congr_arg (fun a : Fin r →₀ ℕ => a i) hp
        simp only [Finsupp.add_apply, h1, Finsupp.tsub_apply] at this ⊢
        omega
      · simp
    · intro hnot; exfalso; apply hnot
      rw [mem_antidiag_iff]
      ext i
      have := hle i
      simp only [Finsupp.add_apply, Finsupp.tsub_apply]
      omega
  · rw [if_neg hle]
    refine Finset.sum_eq_zero fun p hp => ?_
    rw [mem_antidiag_iff] at hp
    rw [coeff_tateMonomial]
    split_ifs with h1
    · exfalso; apply hle; intro i
      have := congr_arg (fun a : Fin r →₀ ℕ => a i) hp
      simp only [Finsupp.add_apply, h1] at this; omega
    · simp

private theorem tateMonomial_eq_prod {K : Type u} [NormedField K] [IsUltrametricDist K] {r : ℕ}
    (α : Fin r →₀ ℕ) :
    tateMonomial (K := K) α = ∏ i : Fin r, tateX i ^ (α i) := by
  unfold tateMonomial
  rw [MvPolynomial.monomial_eq, map_one, one_mul,
    Finsupp.prod_fintype _ _ (fun _ => pow_zero _), map_prod]
  refine Finset.prod_congr rfl fun i _ => by rw [map_pow, polyToTate_X]

private noncomputable def tateMaxIdeal (K : Type u) [NormedField K] [IsUltrametricDist K]
    (r : ℕ) : Ideal (TateAlgebraO K r) :=
  Ideal.span (Set.range (tateX (K := K) (d := r)))

private theorem tateMonomial_mem_pow {K : Type u} [NormedField K] [IsUltrametricDist K] {r : ℕ}
    (α : Fin r →₀ ℕ) :
    tateMonomial (K := K) α ∈ (tateMaxIdeal K r) ^ (totalDeg α) := by
  rw [tateMonomial_eq_prod]
  have hprod : ∀ (s : Finset (Fin r)),
      ∏ i ∈ s, tateX (K := K) i ^ (α i) ∈ (tateMaxIdeal K r) ^ (∑ i ∈ s, α i) := by
    intro s
    classical
    refine Finset.induction_on s (by simp) ?_
    intro i t hi iht
    rw [Finset.prod_insert hi, Finset.sum_insert hi, pow_add]
    refine Ideal.mul_mem_mul ?_ iht
    have hmem : tateX (K := K) i ∈ tateMaxIdeal K r := Ideal.subset_span ⟨i, rfl⟩
    exact Ideal.pow_mem_pow hmem (α i)
  exact hprod Finset.univ

private noncomputable def prefixDeg : ∀ {r : ℕ}, ℕ → (Fin r →₀ ℕ) → (Fin r →₀ ℕ)
  | 0, _, _ => 0
  | _ + 1, N, J =>
    let k := min N (J (Fin.last _))
    snocFinsupp (prefixDeg (N - k) (initFinsupp J)) k

private theorem prefixDeg_le : ∀ {r : ℕ} (N : ℕ) (J : Fin r →₀ ℕ) (i : Fin r),
    prefixDeg N J i ≤ J i
  | 0, _, _, i => Fin.elim0 i
  | r + 1, N, J, i => by
    unfold prefixDeg
    refine Fin.lastCases ?_ ?_ i
    · simp only [snocFinsupp_last]; exact min_le_right _ _
    · intro j
      have ih := prefixDeg_le (N - min N (J (Fin.last r))) (initFinsupp J) j
      simpa [snocFinsupp, initFinsupp] using ih

private theorem totalDeg_prefixDeg : ∀ {r : ℕ} (N : ℕ) (J : Fin r →₀ ℕ),
    N ≤ totalDeg J → totalDeg (prefixDeg N J) = N
  | 0, N, J, h => by
    simp only [totalDeg, Finset.univ_eq_empty, Finset.sum_empty] at h ⊢; omega
  | r + 1, N, J, h => by
    unfold prefixDeg
    have hJ : totalDeg J = totalDeg (initFinsupp J) + J (Fin.last r) := by
      simp only [totalDeg, Fin.sum_univ_castSucc, initFinsupp]; rfl
    rw [totalDeg_snocFinsupp]
    have hle : N - min N (J (Fin.last r)) ≤ totalDeg (initFinsupp J) := by omega
    rw [totalDeg_prefixDeg (N - min N (J (Fin.last r))) (initFinsupp J) hle]
    omega

private theorem mem_tateMaxIdeal_pow_iff {K : Type u} [NormedField K] [IsUltrametricDist K]
    {r : ℕ} (N : ℕ) (f : TateAlgebraO K r) :
    f ∈ (tateMaxIdeal K r) ^ N ↔ ∀ J : Fin r →₀ ℕ, totalDeg J < N → f.coeff J = 0 := by
  refine ⟨?_, ?_⟩
  · have hle : ∀ n : ℕ, (tateMaxIdeal K r) ^ n ≤
        { carrier := {g : TateAlgebraO K r | ∀ J, totalDeg J < n → g.coeff J = 0}
          add_mem' := fun {a b} ha hb J hJ => by rw [tate_coeff_add, ha J hJ, hb J hJ, add_zero]
          zero_mem' := fun J _ => tate_coeff_zero J
          smul_mem' := fun c a ha J hJ => by
            rw [smul_eq_mul, tate_coeff_mul]
            refine Finset.sum_eq_zero fun p hp => ?_
            rw [mem_antidiag_iff] at hp
            have htd : totalDeg p.1 + totalDeg p.2 = totalDeg J := by
              rw [← hp]; simp only [totalDeg, Finsupp.add_apply, Finset.sum_add_distrib]
            rw [ha p.2 (by omega), mul_zero] : Ideal (TateAlgebraO K r) } := by
      intro n
      induction n with
      | zero => intro g _ J hJ; omega
      | succ m ih =>
        rw [pow_succ, Ideal.mul_le]
        intro a ha b hb J hJ
        have hb0 : b.coeff 0 = 0 := by
          have h1 : tateMaxIdeal K r ≤
              { carrier := {g : TateAlgebraO K r | g.coeff 0 = 0}
                add_mem' := fun {x y} hx hy => by
                  show (x + y).coeff 0 = 0
                  rw [tate_coeff_add, hx, hy, add_zero]
                zero_mem' := tate_coeff_zero 0
                smul_mem' := fun c x hx => by
                  show (c * x).coeff 0 = 0
                  rw [tate_coeff_mul, Finset.sum_eq_single (0, 0)]
                  · rw [hx, mul_zero]
                  · intro p hp hne
                    rw [mem_antidiag_iff] at hp
                    exfalso; apply hne
                    have h1 : p.1 = 0 := by
                      ext i
                      have := congr_arg (fun a : Fin r →₀ ℕ => a i) hp
                      rw [Finsupp.zero_apply]; simp at this; omega
                    have h2 : p.2 = 0 := by rw [h1, zero_add] at hp; exact hp
                    exact Prod.ext h1 h2
                  · intro hnot; exact absurd (mem_antidiag_iff.mpr (zero_add 0)) hnot :
                  Ideal (TateAlgebraO K r) } := by
            rw [tateMaxIdeal, Ideal.span_le]
            rintro _ ⟨i, rfl⟩
            show (tateX (K := K) i).coeff 0 = 0
            change (if (0 : Fin r →₀ ℕ) = Finsupp.single i 1 then (1 : K) else 0) = 0
            rw [if_neg]
            intro h; have := congr_arg (fun a : Fin r →₀ ℕ => a i) h; simp at this
          exact h1 hb
        rw [tate_coeff_mul]
        refine Finset.sum_eq_zero fun p hp => ?_
        rw [mem_antidiag_iff] at hp
        have htd : totalDeg p.1 + totalDeg p.2 = totalDeg J := by
          rw [← hp]; simp only [totalDeg, Finsupp.add_apply, Finset.sum_add_distrib]
        by_cases hp1 : totalDeg p.1 < m
        · rw [ih ha p.1 hp1, zero_mul]
        · have hp2 : totalDeg p.2 = 0 := by omega
          have hp20 : p.2 = 0 := by
            ext i
            have := apply_le_totalDeg p.2 i
            rw [Finsupp.zero_apply]; omega
          rw [hp20, hb0, mul_zero]
    exact fun hf => hle N hf
  · intro hf
    classical
    let eqN : Finset (Fin r →₀ ℕ) := (boxDeg r N).filter fun α => totalDeg α = N
    let piece (α : Fin r →₀ ℕ) : TateAlgebraO K r :=
      { coeff := fun L => if prefixDeg N (L + α) = α then f.coeff (L + α) else 0
        norm_le_one := fun L => by split_ifs; exact f.norm_le_one _; simp
        tendsto_zero := by
          refine squeeze_zero (fun _ => norm_nonneg _)
            (fun L => by split_ifs; exact le_rfl; simp) ?_
          exact f.tendsto_zero.comp (add_left_injective α).tendsto_cofinite }
    have hsum : f = ∑ α ∈ eqN, tateMonomial α * piece α := by
      refine tate_ext fun J => ?_
      have hsc : (∑ α ∈ eqN, tateMonomial α * piece α).coeff J =
          ∑ α ∈ eqN, (tateMonomial α * piece α).coeff J := by
        let evJ : TateAlgebraO K r →+ K :=
          { toFun := fun a => a.coeff J
            map_zero' := tate_coeff_zero J
            map_add' := fun a b => tate_coeff_add a b J }
        exact map_sum evJ _ _
      rw [hsc]
      simp_rw [coeff_tateMonomial_mul]
      by_cases hlt : totalDeg J < N
      · rw [hf J hlt]
        symm
        refine Finset.sum_eq_zero fun α hα => ?_
        have hαN : totalDeg α = N := (Finset.mem_filter.mp hα).2
        rw [if_neg]
        intro hle
        have : totalDeg α ≤ totalDeg J := Finset.sum_le_sum fun i _ => hle i
        omega
      · have hge : N ≤ totalDeg J := not_lt.mp hlt
        let α₀ := prefixDeg N J
        have hα₀_td : totalDeg α₀ = N := totalDeg_prefixDeg N J hge
        have hα₀_le : ∀ i, α₀ i ≤ J i := prefixDeg_le N J
        have hα₀_mem : α₀ ∈ eqN :=
          Finset.mem_filter.mpr ⟨mem_boxDeg_of_totalDeg_le hα₀_td.le, hα₀_td⟩
        have hsub_add : ∀ α : Fin r →₀ ℕ, (∀ i, α i ≤ J i) → (J - α) + α = J := fun α hle => by
          ext i; have := hle i; simp only [Finsupp.add_apply, Finsupp.tsub_apply]; omega
        rw [Finset.sum_eq_single α₀]
        · rw [if_pos hα₀_le]
          change f.coeff J = if prefixDeg N ((J - α₀) + α₀) = α₀ then f.coeff ((J - α₀) + α₀) else 0
          rw [hsub_add α₀ hα₀_le, if_pos rfl]
        · intro α _ hne
          split_ifs with hle
          · change (if prefixDeg N ((J - α) + α) = α then f.coeff ((J - α) + α) else 0) = 0
            rw [hsub_add α hle, if_neg (Ne.symm hne)]
          · rfl
        · intro hnot; exact absurd hα₀_mem hnot
    rw [hsum]
    refine Ideal.sum_mem _ fun α hα => ?_
    have hαN : totalDeg α = N := (Finset.mem_filter.mp hα).2
    have hm : tateMonomial (K := K) α ∈ (tateMaxIdeal K r) ^ N := by
      rw [← hαN]; exact tateMonomial_mem_pow α
    exact Ideal.mul_mem_right _ _ hm

/-- Direct `K`-algebra structure on `Localization.Away (algebraMap O B ϖ)`. -/
private theorem exists_pow_mul_mem_unitDisk {K : Type u} [NontriviallyNormedField K]
    [IsUltrametricDist K] (ϖ : unitDiskSubring K) (hϖ0 : 0 < ‖(ϖ : K)‖) (hϖ1 : ‖(ϖ : K)‖ < 1)
    (x : K) : ∃ k : ℕ, ‖(ϖ : K) ^ k * x‖ ≤ 1 := by
  have hlim : Tendsto (fun k : ℕ => ‖(ϖ : K)‖ ^ k * ‖x‖) atTop (nhds (0 * ‖x‖)) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one hϖ0.le hϖ1).mul_const ‖x‖
  rw [zero_mul] at hlim
  have hev := (Metric.tendsto_nhds.mp hlim) 1 zero_lt_one
  rw [Filter.eventually_atTop] at hev
  obtain ⟨k, hk⟩ := hev
  refine ⟨k, ?_⟩
  have h1 := hk k le_rfl
  rw [Real.dist_eq, sub_zero,
    abs_of_nonneg (mul_nonneg (pow_nonneg hϖ0.le k) (norm_nonneg x))] at h1
  rw [norm_mul, norm_pow]; exact h1.le

private noncomputable def locKRingHom {K : Type u} [NontriviallyNormedField K]
    [IsUltrametricDist K] (ϖ : unitDiskSubring K) (hϖ0 : 0 < ‖(ϖ : K)‖) (hϖ1 : ‖(ϖ : K)‖ < 1)
    (B : Type u) [CommRing B] [Algebra (unitDiskSubring K) B] :
    K →+* Localization.Away (algebraMap (unitDiskSubring K) B ϖ) := by
  let L := Localization.Away (algebraMap (unitDiskSubring K) B ϖ)
  let mkL (k : ℕ) (a : unitDiskSubring K) : L :=
    IsLocalization.mk' (M := Submonoid.powers (algebraMap (unitDiskSubring K) B ϖ)) L
      (algebraMap (unitDiskSubring K) B a)
      ⟨(algebraMap (unitDiskSubring K) B ϖ) ^ k, ⟨k, rfl⟩⟩
  have hmk_eq : ∀ (x : K) (k₁ k₂ : ℕ) (h₁ : ‖(ϖ : K) ^ k₁ * x‖ ≤ 1)
      (h₂ : ‖(ϖ : K) ^ k₂ * x‖ ≤ 1),
      mkL k₁ ⟨(ϖ : K) ^ k₁ * x, h₁⟩ = mkL k₂ ⟨(ϖ : K) ^ k₂ * x, h₂⟩ := by
    intro x k₁ k₂ h₁ h₂
    dsimp only [mkL]
    rw [IsLocalization.mk'_eq_iff_eq]
    have hsub : (⟨(ϖ : K) ^ k₁ * x, h₁⟩ : unitDiskSubring K) * ϖ ^ k₂ =
        (⟨(ϖ : K) ^ k₂ * x, h₂⟩ : unitDiskSubring K) * ϖ ^ k₁ := by
      apply Subtype.ext; simp only [Subring.coe_mul, SubmonoidClass.coe_pow]; ring
    have hmap := congr_arg ((algebraMap B L).comp (algebraMap (unitDiskSubring K) B)) hsub
    simp only [RingHom.comp_apply, map_mul, map_pow] at hmap ⊢
    rw [mul_comm, hmap, mul_comm]
  let f : K → L := fun x =>
    let k := Classical.choose (exists_pow_mul_mem_unitDisk ϖ hϖ0 hϖ1 x)
    mkL k ⟨(ϖ : K) ^ k * x, Classical.choose_spec (exists_pow_mul_mem_unitDisk ϖ hϖ0 hϖ1 x)⟩
  have hf_eq : ∀ (x : K) (k : ℕ) (h : ‖(ϖ : K) ^ k * x‖ ≤ 1),
      f x = mkL k ⟨(ϖ : K) ^ k * x, h⟩ := fun x k h =>
    hmk_eq x _ k (Classical.choose_spec (exists_pow_mul_mem_unitDisk ϖ hϖ0 hϖ1 x)) h
  refine
    { toFun := f
      map_one' := by
        rw [hf_eq 1 0 (by simp)]
        dsimp only [mkL]
        have h1 : (⟨(ϖ : K) ^ 0 * 1, by simp⟩ : unitDiskSubring K) = 1 := Subtype.ext (by simp)
        rw [h1, map_one]
        have hden : (⟨(algebraMap (unitDiskSubring K) B ϖ) ^ 0, ⟨0, rfl⟩⟩ :
            Submonoid.powers (algebraMap (unitDiskSubring K) B ϖ)) = 1 := Subtype.ext (by simp)
        rw [hden, IsLocalization.mk'_one, map_one]
      map_zero' := by
        rw [hf_eq 0 0 (by simp)]
        dsimp only [mkL]
        have h0 : (⟨(ϖ : K) ^ 0 * 0, by simp⟩ : unitDiskSubring K) = 0 := Subtype.ext (by simp)
        rw [h0, map_zero, IsLocalization.mk'_zero]
      map_mul' := fun x y => by
        obtain ⟨kx, hkx⟩ := exists_pow_mul_mem_unitDisk ϖ hϖ0 hϖ1 x
        obtain ⟨ky, hky⟩ := exists_pow_mul_mem_unitDisk ϖ hϖ0 hϖ1 y
        have hxy : ‖(ϖ : K) ^ (kx + ky) * (x * y)‖ ≤ 1 := by
          have : (ϖ : K) ^ (kx + ky) * (x * y) = ((ϖ : K) ^ kx * x) * ((ϖ : K) ^ ky * y) := by
            rw [pow_add]; ring
          rw [this, norm_mul]
          exact mul_le_one₀ hkx (norm_nonneg _) hky
        rw [hf_eq x kx hkx, hf_eq y ky hky, hf_eq (x * y) (kx + ky) hxy]
        dsimp only [mkL]
        rw [← IsLocalization.mk'_mul]
        have h1 : (⟨(ϖ : K) ^ (kx + ky) * (x * y), hxy⟩ : unitDiskSubring K) =
            ⟨(ϖ : K) ^ kx * x, hkx⟩ * ⟨(ϖ : K) ^ ky * y, hky⟩ := by
          apply Subtype.ext; simp only [Subring.coe_mul, pow_add]; ring
        rw [h1, map_mul]
        congr 1; ext; simp [pow_add]
      map_add' := fun x y => by
        obtain ⟨kx, hkx⟩ := exists_pow_mul_mem_unitDisk ϖ hϖ0 hϖ1 x
        obtain ⟨ky, hky⟩ := exists_pow_mul_mem_unitDisk ϖ hϖ0 hϖ1 y
        let k := max kx ky
        have hkx' : ‖(ϖ : K) ^ k * x‖ ≤ 1 := by
          have : (ϖ : K) ^ k * x = (ϖ : K) ^ (k - kx) * ((ϖ : K) ^ kx * x) := by
            rw [← mul_assoc, ← pow_add, Nat.sub_add_cancel (le_max_left _ _)]
          rw [this, norm_mul, norm_pow]
          exact mul_le_one₀ (pow_le_one₀ (norm_nonneg _) ϖ.2) (norm_nonneg _) hkx
        have hky' : ‖(ϖ : K) ^ k * y‖ ≤ 1 := by
          have : (ϖ : K) ^ k * y = (ϖ : K) ^ (k - ky) * ((ϖ : K) ^ ky * y) := by
            rw [← mul_assoc, ← pow_add, Nat.sub_add_cancel (le_max_right _ _)]
          rw [this, norm_mul, norm_pow]
          exact mul_le_one₀ (pow_le_one₀ (norm_nonneg _) ϖ.2) (norm_nonneg _) hky
        have hxy : ‖(ϖ : K) ^ k * (x + y)‖ ≤ 1 := by
          rw [mul_add]
          exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le hkx' hky')
        rw [hf_eq x k hkx', hf_eq y k hky', hf_eq (x + y) k hxy]
        dsimp only [mkL]
        let s : Submonoid.powers (algebraMap (unitDiskSubring K) B ϖ) :=
          ⟨(algebraMap (unitDiskSubring K) B ϖ) ^ k, ⟨k, rfl⟩⟩
        rw [IsLocalization.mk'_eq_iff_eq_mul, add_mul]
        change (algebraMap B L) ((algebraMap (unitDiskSubring K) B) ⟨(ϖ : K) ^ k * (x + y), hxy⟩) =
          IsLocalization.mk' L _ s * (algebraMap B L) s +
          IsLocalization.mk' L _ s * (algebraMap B L) s
        rw [IsLocalization.mk'_spec L _ s, IsLocalization.mk'_spec L _ s]
        have hsub : (⟨(ϖ : K) ^ k * (x + y), hxy⟩ : unitDiskSubring K) =
            ⟨(ϖ : K) ^ k * x, hkx'⟩ + ⟨(ϖ : K) ^ k * y, hky'⟩ := by
          apply Subtype.ext; simp only [Subring.coe_add]; ring
        rw [hsub, map_add, map_add] }

private theorem locKRingHom_coe_O {K : Type u} [NontriviallyNormedField K] [IsUltrametricDist K]
    (ϖ : unitDiskSubring K) (hϖ0 : 0 < ‖(ϖ : K)‖) (hϖ1 : ‖(ϖ : K)‖ < 1)
    (B : Type u) [CommRing B] [Algebra (unitDiskSubring K) B] (c : unitDiskSubring K) :
    locKRingHom ϖ hϖ0 hϖ1 B (c : K) =
      algebraMap B (Localization.Away (algebraMap (unitDiskSubring K) B ϖ))
        (algebraMap (unitDiskSubring K) B c) := by
  change (let k := Classical.choose (exists_pow_mul_mem_unitDisk ϖ hϖ0 hϖ1 (c : K))
    IsLocalization.mk' (M := Submonoid.powers (algebraMap (unitDiskSubring K) B ϖ))
      (Localization.Away (algebraMap (unitDiskSubring K) B ϖ))
      (algebraMap (unitDiskSubring K) B
        ⟨(ϖ : K) ^ k * (c : K),
          Classical.choose_spec (exists_pow_mul_mem_unitDisk ϖ hϖ0 hϖ1 (c : K))⟩)
      ⟨(algebraMap (unitDiskSubring K) B ϖ) ^ k, ⟨k, rfl⟩⟩) = _
  set k := Classical.choose (exists_pow_mul_mem_unitDisk ϖ hϖ0 hϖ1 (c : K))
  rw [IsLocalization.mk'_eq_iff_eq_mul, ← map_mul]
  have hsub : (⟨(ϖ : K) ^ k * (c : K),
      Classical.choose_spec (exists_pow_mul_mem_unitDisk ϖ hϖ0 hϖ1 (c : K))⟩ : unitDiskSubring K) =
      c * ϖ ^ k := by
    apply Subtype.ext; simp only [Subring.coe_mul, SubmonoidClass.coe_pow]; ring
  rw [hsub, map_mul, map_pow]

/-- Wrapper giving a diamond-free `Algebra K` instance on `Localization.Away ϖ B`. -/
private def LocK {K : Type u} [NontriviallyNormedField K] [IsUltrametricDist K]
    (ϖ : unitDiskSubring K) (_hϖ0 : 0 < ‖(ϖ : K)‖) (_hϖ1 : ‖(ϖ : K)‖ < 1)
    (B : Type u) [CommRing B] [Algebra (unitDiskSubring K) B] : Type u :=
  Localization.Away (algebraMap (unitDiskSubring K) B ϖ)

private noncomputable instance locKCommRing {K : Type u} [NontriviallyNormedField K]
    [IsUltrametricDist K] (ϖ : unitDiskSubring K) (hϖ0 : 0 < ‖(ϖ : K)‖) (hϖ1 : ‖(ϖ : K)‖ < 1)
    (B : Type u) [CommRing B] [Algebra (unitDiskSubring K) B] :
    CommRing (LocK ϖ hϖ0 hϖ1 B) :=
  inferInstanceAs (CommRing (Localization.Away (algebraMap (unitDiskSubring K) B ϖ)))

private noncomputable instance locKAlgebraK {K : Type u} [NontriviallyNormedField K]
    [IsUltrametricDist K] (ϖ : unitDiskSubring K) (hϖ0 : 0 < ‖(ϖ : K)‖) (hϖ1 : ‖(ϖ : K)‖ < 1)
    (B : Type u) [CommRing B] [Algebra (unitDiskSubring K) B] :
    Algebra K (LocK ϖ hϖ0 hϖ1 B) :=
  (locKRingHom ϖ hϖ0 hϖ1 B).toAlgebra

private noncomputable def toLocK {K : Type u} [NontriviallyNormedField K] [IsUltrametricDist K]
    (ϖ : unitDiskSubring K) (hϖ0 : 0 < ‖(ϖ : K)‖) (hϖ1 : ‖(ϖ : K)‖ < 1)
    (B : Type u) [CommRing B] [Algebra (unitDiskSubring K) B] :
    B →+* LocK ϖ hϖ0 hϖ1 B :=
  algebraMap B (Localization.Away (algebraMap (unitDiskSubring K) B ϖ))

private theorem toLocK_algebraMap_O {K : Type u} [NontriviallyNormedField K] [IsUltrametricDist K]
    (ϖ : unitDiskSubring K) (hϖ0 : 0 < ‖(ϖ : K)‖) (hϖ1 : ‖(ϖ : K)‖ < 1)
    (B : Type u) [CommRing B] [Algebra (unitDiskSubring K) B] (c : unitDiskSubring K) :
    toLocK ϖ hϖ0 hϖ1 B (algebraMap (unitDiskSubring K) B c) =
      algebraMap K (LocK ϖ hϖ0 hϖ1 B) (c : K) :=
  (locKRingHom_coe_O ϖ hϖ0 hϖ1 B c).symm

private theorem locK_surj {K : Type u} [NontriviallyNormedField K] [IsUltrametricDist K]
    (ϖ : unitDiskSubring K) (hϖ0 : 0 < ‖(ϖ : K)‖) (hϖ1 : ‖(ϖ : K)‖ < 1)
    (B : Type u) [CommRing B] [Algebra (unitDiskSubring K) B] (z : LocK ϖ hϖ0 hϖ1 B) :
    ∃ (b : B) (k : ℕ), z = ((ϖ : K) ^ k)⁻¹ • toLocK ϖ hϖ0 hϖ1 B b := by
  let z' : Localization.Away (algebraMap (unitDiskSubring K) B ϖ) := z
  obtain ⟨⟨b, ⟨_, ⟨k, rfl⟩⟩⟩, hz⟩ :=
    IsLocalization.surj (M := Submonoid.powers (algebraMap (unitDiskSubring K) B ϖ)) z'
  refine ⟨b, k, ?_⟩
  have hϖk : ((ϖ : K) ^ k) ≠ 0 := pow_ne_zero k (norm_pos_iff.mp hϖ0)
  have hmap : toLocK ϖ hϖ0 hϖ1 B ((algebraMap (unitDiskSubring K) B ϖ) ^ k) =
      algebraMap K (LocK ϖ hϖ0 hϖ1 B) ((ϖ : K) ^ k) := by
    rw [← map_pow, ← SubmonoidClass.coe_pow]
    exact toLocK_algebraMap_O ϖ hϖ0 hϖ1 B (ϖ ^ k)
  change z * toLocK ϖ hϖ0 hϖ1 B ((algebraMap (unitDiskSubring K) B ϖ) ^ k) =
    toLocK ϖ hϖ0 hϖ1 B b at hz
  rw [hmap] at hz
  rw [Algebra.smul_def, ← hz, mul_comm z, ← mul_assoc, ← map_mul, inv_mul_cancel₀ hϖk,
    map_one, one_mul]

private theorem toLocK_eq_zero_iff {K : Type u} [NontriviallyNormedField K] [IsUltrametricDist K]
    (ϖ : unitDiskSubring K) (hϖ0 : 0 < ‖(ϖ : K)‖) (hϖ1 : ‖(ϖ : K)‖ < 1)
    (B : Type u) [CommRing B] [Algebra (unitDiskSubring K) B]
    (htf : ∀ (c : unitDiskSubring K) (x : B), c ≠ 0 → c • x = 0 → x = 0) (b : B) :
    toLocK ϖ hϖ0 hϖ1 B b = 0 ↔ b = 0 := by
  refine ⟨fun h => ?_, fun h => by rw [h, map_zero]⟩
  have h0 : algebraMap B (Localization.Away (algebraMap (unitDiskSubring K) B ϖ)) b =
      algebraMap B (Localization.Away (algebraMap (unitDiskSubring K) B ϖ)) 0 := by
    change toLocK ϖ hϖ0 hϖ1 B b = toLocK ϖ hϖ0 hϖ1 B 0
    rw [h, map_zero]
  obtain ⟨⟨_, ⟨k, rfl⟩⟩, hk⟩ :=
    (IsLocalization.eq_iff_exists (M := Submonoid.powers (algebraMap (unitDiskSubring K) B ϖ))
      (S := Localization.Away (algebraMap (unitDiskSubring K) B ϖ))).mp h0
  dsimp only at hk
  rw [mul_zero, ← map_pow, ← Algebra.smul_def] at hk
  exact htf (ϖ ^ k) b (fun hz => pow_ne_zero k (norm_pos_iff.mp hϖ0) (by
    have := congr_arg Subtype.val hz; simpa using this)) hk

private theorem locK_isDomain {K : Type u} [NontriviallyNormedField K] [IsUltrametricDist K]
    (ϖ : unitDiskSubring K) (hϖ0 : 0 < ‖(ϖ : K)‖) (hϖ1 : ‖(ϖ : K)‖ < 1)
    (B : Type u) [CommRing B] [IsDomain B] [Algebra (unitDiskSubring K) B]
    (hϖB : algebraMap (unitDiskSubring K) B ϖ ≠ 0) :
    IsDomain (LocK ϖ hϖ0 hϖ1 B) := by
  have hsub : Submonoid.powers (algebraMap (unitDiskSubring K) B ϖ) ≤ nonZeroDivisors B := by
    rintro _ ⟨k, rfl⟩
    exact mem_nonZeroDivisors_of_ne_zero (pow_ne_zero k hϖB)
  exact IsLocalization.isDomain_of_le_nonZeroDivisors
    (Localization.Away (algebraMap (unitDiskSubring K) B ϖ)) hsub

private noncomputable def locKMap {K : Type u} [NontriviallyNormedField K] [IsUltrametricDist K]
    (ϖ : unitDiskSubring K) (hϖ0 : 0 < ‖(ϖ : K)‖) (hϖ1 : ‖(ϖ : K)‖ < 1)
    {B₁ B₂ : Type u} [CommRing B₁] [CommRing B₂]
    [Algebra (unitDiskSubring K) B₁] [Algebra (unitDiskSubring K) B₂]
    (f : B₁ →ₐ[unitDiskSubring K] B₂) :
    LocK ϖ hϖ0 hϖ1 B₁ →ₐ[K] LocK ϖ hϖ0 hϖ1 B₂ := by
  let g : B₁ →+* Localization.Away (algebraMap (unitDiskSubring K) B₂ ϖ) :=
    (algebraMap B₂ (Localization.Away (algebraMap (unitDiskSubring K) B₂ ϖ))).comp f.toRingHom
  have hunit : IsUnit (g (algebraMap (unitDiskSubring K) B₁ ϖ)) := by
    change IsUnit (algebraMap B₂ (Localization.Away (algebraMap (unitDiskSubring K) B₂ ϖ))
      (f (algebraMap (unitDiskSubring K) B₁ ϖ)))
    rw [f.commutes]
    exact IsLocalization.Away.algebraMap_isUnit
      (S := Localization.Away (algebraMap (unitDiskSubring K) B₂ ϖ))
      (algebraMap (unitDiskSubring K) B₂ ϖ)
  let h : LocK ϖ hϖ0 hϖ1 B₁ →+* LocK ϖ hϖ0 hϖ1 B₂ :=
    IsLocalization.Away.lift (S := Localization.Away (algebraMap (unitDiskSubring K) B₁ ϖ))
      (algebraMap (unitDiskSubring K) B₁ ϖ) hunit
  refine { toRingHom := h, commutes' := fun x => ?_ }
  obtain ⟨k, hk⟩ := exists_pow_mul_mem_unitDisk ϖ hϖ0 hϖ1 x
  have hϖk : ((ϖ : K) ^ k) ≠ 0 := pow_ne_zero k (norm_pos_iff.mp hϖ0)
  have hmul : algebraMap K (LocK ϖ hϖ0 hϖ1 B₁) ((ϖ : K) ^ k) *
      algebraMap K (LocK ϖ hϖ0 hϖ1 B₁) x =
      toLocK ϖ hϖ0 hϖ1 B₁ (algebraMap (unitDiskSubring K) B₁ ⟨(ϖ : K) ^ k * x, hk⟩) := by
    rw [← map_mul, toLocK_algebraMap_O]
  have h1 := congr_arg h hmul
  rw [map_mul] at h1
  have hlift : ∀ b : B₁, h (toLocK ϖ hϖ0 hϖ1 B₁ b) = toLocK ϖ hϖ0 hϖ1 B₂ (f b) := fun b =>
    IsLocalization.Away.lift_eq (S := Localization.Away (algebraMap (unitDiskSubring K) B₁ ϖ))
      (algebraMap (unitDiskSubring K) B₁ ϖ) hunit b
  have hϖ_map : h (algebraMap K (LocK ϖ hϖ0 hϖ1 B₁) ((ϖ : K) ^ k)) =
      algebraMap K (LocK ϖ hϖ0 hϖ1 B₂) ((ϖ : K) ^ k) := by
    rw [← SubmonoidClass.coe_pow, ← toLocK_algebraMap_O, hlift, f.commutes, toLocK_algebraMap_O]
  rw [hϖ_map, hlift, f.commutes, toLocK_algebraMap_O] at h1
  have h2 : algebraMap K (LocK ϖ hϖ0 hϖ1 B₂) ((ϖ : K) ^ k) *
      h (algebraMap K (LocK ϖ hϖ0 hϖ1 B₁) x) =
      algebraMap K (LocK ϖ hϖ0 hϖ1 B₂) ((ϖ : K) ^ k) *
      algebraMap K (LocK ϖ hϖ0 hϖ1 B₂) x := by
    rw [h1, ← map_mul]
  have h3 := congr_arg (algebraMap K (LocK ϖ hϖ0 hϖ1 B₂) ((ϖ : K) ^ k)⁻¹ * ·) h2
  rw [← mul_assoc, ← mul_assoc, ← map_mul, inv_mul_cancel₀ hϖk, map_one, one_mul, one_mul] at h3
  exact h3

private theorem locKMap_toLocK {K : Type u} [NontriviallyNormedField K] [IsUltrametricDist K]
    (ϖ : unitDiskSubring K) (hϖ0 : 0 < ‖(ϖ : K)‖) (hϖ1 : ‖(ϖ : K)‖ < 1)
    {B₁ B₂ : Type u} [CommRing B₁] [CommRing B₂]
    [Algebra (unitDiskSubring K) B₁] [Algebra (unitDiskSubring K) B₂]
    (f : B₁ →ₐ[unitDiskSubring K] B₂) (b : B₁) :
    locKMap ϖ hϖ0 hϖ1 f (toLocK ϖ hϖ0 hϖ1 B₁ b) = toLocK ϖ hϖ0 hϖ1 B₂ (f b) := by
  unfold locKMap toLocK
  exact IsLocalization.Away.lift_eq (S := Localization.Away (algebraMap (unitDiskSubring K) B₁ ϖ))
    (algebraMap (unitDiskSubring K) B₁ ϖ)
    (by
      change IsUnit (algebraMap B₂ (Localization.Away (algebraMap (unitDiskSubring K) B₂ ϖ))
        (f (algebraMap (unitDiskSubring K) B₁ ϖ)))
      rw [f.commutes]
      exact IsLocalization.Away.algebraMap_isUnit
        (S := Localization.Away (algebraMap (unitDiskSubring K) B₂ ϖ))
        (algebraMap (unitDiskSubring K) B₂ ϖ)) b

/-- Helper: in any `K`-algebra, if `a` is a unit killed by a nonzero polynomial `p ∈ K[X]`,
then `a⁻¹` is a polynomial in `a`. -/
private theorem exists_poly_inv_of_aeval_zero {K : Type u} [Field K] {A : Type*} [CommRing A]
    [Algebra K A] {a : A} (ha : IsUnit a) :
    ∀ (p : Polynomial K), p ≠ 0 → Polynomial.aeval a p = 0 →
      ∃ q : Polynomial K, a * Polynomial.aeval a q = 1 := by
  intro p
  induction hd : p.natDegree using Nat.strong_induction_on generalizing p with
  | h n ih =>
    intro hp0 hpa
    by_cases hc0 : p.coeff 0 ≠ 0
    · have hsplit := Polynomial.X_mul_divX_add p
      have heval := congr_arg (Polynomial.aeval a) hsplit
      rw [hpa, map_add, map_mul, Polynomial.aeval_X, Polynomial.aeval_C] at heval
      refine ⟨Polynomial.C (-(p.coeff 0)⁻¹) * p.divX, ?_⟩
      rw [map_mul, Polynomial.aeval_C, mul_left_comm]
      have hsub : a * Polynomial.aeval a p.divX = -(algebraMap K A (p.coeff 0)) := by
        linear_combination heval
      rw [hsub, mul_neg, ← map_mul, neg_mul, inv_mul_cancel₀ hc0, map_neg, map_one, neg_neg]
    · push Not at hc0
      have hsplit : Polynomial.X * p.divX = p := by
        have := Polynomial.X_mul_divX_add p
        rwa [hc0, map_zero, add_zero] at this
      have hdiv_ne : p.divX ≠ 0 := by
        intro h0; rw [h0, mul_zero] at hsplit; exact hp0 hsplit.symm
      have hdeg : p.natDegree = p.divX.natDegree + 1 := by
        have h1 := congr_arg Polynomial.natDegree hsplit
        rw [Polynomial.natDegree_X_mul hdiv_ne] at h1
        exact h1.symm
      have hlt : p.divX.natDegree < n := by omega
      have hdiv_ev : Polynomial.aeval a p.divX = 0 := by
        have hev : a * Polynomial.aeval a p.divX = 0 := by
          have := congr_arg (Polynomial.aeval a) hsplit
          rwa [map_mul, Polynomial.aeval_X, hpa] at this
        exact ha.mul_right_eq_zero.mp hev
      exact ih p.divX.natDegree hlt p.divX rfl hdiv_ne hdiv_ev

/-- Helper: if `x` in a `K`-algebra satisfies a monic polynomial of degree `L`, every `x ^ k`
lies in the `K`-span of `{x ^ i | i < L}`. -/
private theorem pow_mem_span_of_monic_aeval_zero {K : Type u} [Field K] {A : Type*} [CommRing A]
    [Algebra K A] {x : A} {q : Polynomial K} (hqm : q.Monic) (hq0 : Polynomial.aeval x q = 0)
    (k : ℕ) :
    x ^ k ∈ Submodule.span K (Set.range (fun i : Fin q.natDegree => x ^ i.val)) := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    by_cases hlt : k < q.natDegree
    · exact Submodule.subset_span ⟨⟨k, hlt⟩, rfl⟩
    · have hge : q.natDegree ≤ k := not_lt.mp hlt
      have hq_exp : Polynomial.aeval x q =
          (∑ i ∈ Finset.range q.natDegree, q.coeff i • x ^ i) + x ^ q.natDegree := by
        rw [Polynomial.aeval_eq_sum_range, Finset.sum_range_succ, hqm.coeff_natDegree, one_smul]
      rw [hq0] at hq_exp
      have hxL : x ^ q.natDegree = -(∑ i ∈ Finset.range q.natDegree, q.coeff i • x ^ i) := by
        linear_combination -hq_exp
      have hxk : x ^ k = -(∑ i ∈ Finset.range q.natDegree,
          q.coeff i • x ^ (k - q.natDegree + i)) := by
        have h1 : x ^ k = x ^ (k - q.natDegree) * x ^ q.natDegree := by
          rw [← pow_add, Nat.sub_add_cancel hge]
        rw [h1, hxL, mul_neg, Finset.mul_sum]
        congr 1
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Algebra.mul_smul_comm, pow_add]
      rw [hxk]
      refine Submodule.neg_mem _ (Submodule.sum_mem _ fun i hi => ?_)
      refine Submodule.smul_mem _ _ ?_
      exact ih (k - q.natDegree + i) (by have := Finset.mem_range.mp hi; omega)

/-- Helper: `Algebra.lmul` satisfies `(aeval (lmul a) p) 1 = aeval a p`. -/
private theorem aeval_lmul_one {K : Type u} [Field K] {A : Type*} [CommRing A] [Algebra K A]
    (a : A) (p : Polynomial K) :
    (Polynomial.aeval (Algebra.lmul K A a) p) 1 = Polynomial.aeval a p := by
  have hpow : ∀ k : ℕ, ((Algebra.lmul K A a) ^ k) 1 = a ^ k := by
    intro k
    induction k with
    | zero => simp
    | succ m ih =>
      rw [pow_succ', Module.End.mul_apply, ih, pow_succ']; rfl
  rw [Polynomial.aeval_eq_sum_range, Polynomial.aeval_eq_sum_range]
  simp only [LinearMap.sum_apply, LinearMap.smul_apply, hpow]

/-- Embed `O⟨T_0,...,T_{d-1}⟩` into `O⟨T_0,...,T_{d-1}, Y_0,...,Y_d⟩` on the first `d` variables. -/
private noncomputable def embedLeft {K : Type u} [NormedField K] [IsUltrametricDist K] {d e : ℕ} :
    TateAlgebraO K d →ₐ[unitDiskSubring K] TateAlgebraO K (d + e) where
  toFun f :=
    { coeff := fun I =>
        if ∀ j : Fin e, I (Fin.natAdd d j) = 0
        then f.coeff (Finsupp.equivFunOnFinite.symm fun i : Fin d => I (Fin.castAdd e i))
        else 0
      norm_le_one := fun I => by split_ifs; exact f.norm_le_one _; simp
      tendsto_zero := by
        rw [Metric.tendsto_nhds]
        intro ε hε
        have hf := f.tendsto_zero.eventually (Iio_mem_nhds hε)
        rw [Filter.eventually_cofinite] at hf ⊢
        classical
        let liftIdx (J : Fin d →₀ ℕ) : Fin (d + e) →₀ ℕ :=
          Finsupp.equivFunOnFinite.symm (Fin.addCases (fun i => J i) (fun _ => 0))
        refine (hf.toFinset.image liftIdx).finite_toSet.subset ?_
        intro I hI
        have hI' : ¬ ‖if ∀ j : Fin e, I (Fin.natAdd d j) = 0
            then f.coeff (Finsupp.equivFunOnFinite.symm fun i : Fin d => I (Fin.castAdd e i))
            else 0‖ < ε := by
          simpa [Real.dist_eq, abs_of_nonneg (norm_nonneg _)] using hI
        by_contra hnot
        apply hI'
        by_cases hz : ∀ j : Fin e, I (Fin.natAdd d j) = 0
        · rw [if_pos hz]
          let J : Fin d →₀ ℕ := Finsupp.equivFunOnFinite.symm fun i : Fin d => I (Fin.castAdd e i)
          have hJnot : J ∉ hf.toFinset := fun hmem => by
            apply hnot
            refine Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨J, hmem, ?_⟩)
            ext k
            refine Fin.addCases (fun i => ?_) (fun j => ?_) k
            · change (Fin.addCases (fun i => J i) (fun _ => 0) (Fin.castAdd e i)) =
                I (Fin.castAdd e i)
              simp [J]
            · change (Fin.addCases (fun i => J i) (fun _ => 0) (Fin.natAdd d j)) =
                I (Fin.natAdd d j)
              simp [hz j]
          simpa [J] using hJnot
        · rw [if_neg hz, norm_zero]; exact hε }
  map_one' := tate_ext fun I => by
    change (if ∀ j : Fin e, I (Fin.natAdd d j) = 0
        then (1 : TateAlgebraO K d).coeff
          (Finsupp.equivFunOnFinite.symm fun i => I (Fin.castAdd e i))
        else 0) = if I = 0 then 1 else 0
    rw [tate_coeff_one]
    by_cases hI : I = 0
    · subst hI
      have h0 : (Finsupp.equivFunOnFinite.symm fun _ : Fin d => (0 : ℕ)) = 0 := by ext i; simp
      simp [h0]
    · rw [if_neg hI]
      split_ifs with hz hl
      · exfalso; apply hI
        ext k; refine Fin.addCases (fun i => ?_) (fun j => ?_) k
        · simpa using congr_arg (fun a : Fin d →₀ ℕ => a i) hl
        · exact hz j
      · rfl
      · rfl
  map_mul' f g := tate_ext fun I => by
    change (if ∀ j : Fin e, I (Fin.natAdd d j) = 0
        then (f * g).coeff (Finsupp.equivFunOnFinite.symm fun i => I (Fin.castAdd e i))
        else 0) =
      ∑ p ∈ Finset.HasAntidiagonal.antidiagonal I,
        (if ∀ j : Fin e, p.1 (Fin.natAdd d j) = 0
          then f.coeff (Finsupp.equivFunOnFinite.symm fun i => p.1 (Fin.castAdd e i)) else 0) *
        (if ∀ j : Fin e, p.2 (Fin.natAdd d j) = 0
          then g.coeff (Finsupp.equivFunOnFinite.symm fun i => p.2 (Fin.castAdd e i)) else 0)
    let liftIdx (J : Fin d →₀ ℕ) : Fin (d + e) →₀ ℕ :=
      Finsupp.equivFunOnFinite.symm (Fin.addCases (fun i => J i) (fun _ => 0))
    let projIdx (A : Fin (d + e) →₀ ℕ) : Fin d →₀ ℕ :=
      Finsupp.equivFunOnFinite.symm fun i => A (Fin.castAdd e i)
    by_cases hz : ∀ j : Fin e, I (Fin.natAdd d j) = 0
    · rw [if_pos hz, tate_coeff_mul]
      refine Finset.sum_bij (fun q _ => (liftIdx q.1, liftIdx q.2)) ?_ ?_ ?_ ?_
      · intro q hq
        rw [mem_antidiag_iff] at hq ⊢
        ext k; refine Fin.addCases (fun i => ?_) (fun j => ?_) k
        · have := congr_arg (fun a : Fin d →₀ ℕ => a i) hq
          simpa [liftIdx, projIdx] using this
        · simp [liftIdx, hz j]
      · intro q₁ _ q₂ _ h
        have h1 : q₁.1 = q₂.1 := by
          ext i; simpa [liftIdx] using congr_arg (fun p => p.1 (Fin.castAdd e i)) h
        have h2 : q₁.2 = q₂.2 := by
          ext i; simpa [liftIdx] using congr_arg (fun p => p.2 (Fin.castAdd e i)) h
        exact Prod.ext h1 h2
      · intro p hp
        rw [mem_antidiag_iff] at hp
        have hpz : ∀ j : Fin e, p.1 (Fin.natAdd d j) = 0 ∧ p.2 (Fin.natAdd d j) = 0 := fun j => by
          have := congr_arg (fun a : Fin (d + e) →₀ ℕ => a (Fin.natAdd d j)) hp
          simp only [Finsupp.add_apply, hz j] at this; omega
        refine ⟨(projIdx p.1, projIdx p.2), ?_, ?_⟩
        · rw [mem_antidiag_iff]
          ext i
          have := congr_arg (fun a : Fin (d + e) →₀ ℕ => a (Fin.castAdd e i)) hp
          simpa [projIdx] using this
        · refine Prod.ext ?_ ?_
          · ext k; refine Fin.addCases (fun i => by simp [liftIdx, projIdx])
              (fun j => by simp [liftIdx, (hpz j).1]) k
          · ext k; refine Fin.addCases (fun i => by simp [liftIdx, projIdx])
              (fun j => by simp [liftIdx, (hpz j).2]) k
      · intro q _
        have h1 : ∀ j : Fin e, liftIdx q.1 (Fin.natAdd d j) = 0 := fun j => by simp [liftIdx]
        have h2 : ∀ j : Fin e, liftIdx q.2 (Fin.natAdd d j) = 0 := fun j => by simp [liftIdx]
        have hp1 : projIdx (liftIdx q.1) = q.1 := by ext i; simp [liftIdx, projIdx]
        have hp2 : projIdx (liftIdx q.2) = q.2 := by ext i; simp [liftIdx, projIdx]
        rw [if_pos h1, if_pos h2]
        change f.coeff q.1 * g.coeff q.2 =
          f.coeff (projIdx (liftIdx q.1)) * g.coeff (projIdx (liftIdx q.2))
        rw [hp1, hp2]
    · rw [if_neg hz]
      symm
      refine Finset.sum_eq_zero fun p hp => ?_
      rw [mem_antidiag_iff] at hp
      split_ifs with h1 h2
      · exfalso; apply hz; intro j
        have := congr_arg (fun a : Fin (d + e) →₀ ℕ => a (Fin.natAdd d j)) hp
        simp [h1 j, h2 j] at this; exact this.symm
      · simp
      · simp
      · simp
  map_zero' := tate_ext fun I => by simp [tate_coeff_zero]
  map_add' f g := tate_ext fun I => by
    change (if ∀ j : Fin e, I (Fin.natAdd d j) = 0
        then f.coeff (Finsupp.equivFunOnFinite.symm fun i => I (Fin.castAdd e i)) +
             g.coeff (Finsupp.equivFunOnFinite.symm fun i => I (Fin.castAdd e i))
        else 0) =
      (if ∀ j : Fin e, I (Fin.natAdd d j) = 0
        then f.coeff (Finsupp.equivFunOnFinite.symm fun i => I (Fin.castAdd e i)) else 0) +
      (if ∀ j : Fin e, I (Fin.natAdd d j) = 0
        then g.coeff (Finsupp.equivFunOnFinite.symm fun i => I (Fin.castAdd e i)) else 0)
    split_ifs <;> simp
  commutes' c := tate_ext fun I => by
    change (if ∀ j : Fin e, I (Fin.natAdd d j) = 0
        then (if (Finsupp.equivFunOnFinite.symm fun i => I (Fin.castAdd e i)) = 0
          then (c : K) else 0)
        else 0) = if I = 0 then (c : K) else 0
    by_cases hI : I = 0
    · subst hI
      have h0 : (Finsupp.equivFunOnFinite.symm fun _ : Fin d => (0 : ℕ)) = 0 := by ext i; simp
      simp [h0]
    · rw [if_neg hI]
      split_ifs with hz hl
      · exfalso; apply hI
        ext k; refine Fin.addCases (fun i => ?_) (fun j => ?_) k
        · simpa using congr_arg (fun a : Fin d →₀ ℕ => a i) hl
        · exact hz j
      · rfl
      · rfl

private theorem embedLeft_tateX {K : Type u} [NormedField K] [IsUltrametricDist K] {d e : ℕ}
    (i : Fin d) : embedLeft (K := K) (e := e) (tateX i) = tateX (Fin.castAdd e i) := by
  refine tate_ext fun I => ?_
  change (if ∀ j : Fin e, I (Fin.natAdd d j) = 0
      then (if (Finsupp.equivFunOnFinite.symm fun m => I (Fin.castAdd e m)) = Finsupp.single i 1
            then (1 : K) else 0) else 0) =
    if I = Finsupp.single (Fin.castAdd e i) 1 then 1 else 0
  by_cases hI : I = Finsupp.single (Fin.castAdd e i) 1
  · subst hI
    have hz : ∀ j : Fin e, (Finsupp.single (Fin.castAdd e i) 1) (Fin.natAdd d j) = 0 := fun j =>
      Finsupp.single_eq_of_ne (by
        intro h; have := congr_arg Fin.val h; simp at this; omega)
    rw [if_pos rfl, if_pos hz, if_pos]
    ext m
    change (Finsupp.single (Fin.castAdd e i) 1) (Fin.castAdd e m) = (Finsupp.single i 1) m
    by_cases hm : m = i
    · subst hm; simp
    · rw [Finsupp.single_eq_of_ne (by intro h; exact hm (Fin.castAdd_inj.mp h)),
        Finsupp.single_eq_of_ne hm]
  · rw [if_neg hI]
    split_ifs with hz hl
    · exfalso; apply hI
      ext k; refine Fin.addCases (fun m => ?_) (fun j => ?_) k
      · have hm := congr_arg (fun a : Fin d →₀ ℕ => a m) hl
        change I (Fin.castAdd e m) = (Finsupp.single i 1) m at hm
        rw [hm]
        by_cases hmi : m = i
        · subst hmi; simp
        · rw [Finsupp.single_eq_of_ne hmi,
            Finsupp.single_eq_of_ne (by intro h; exact hmi (Fin.castAdd_inj.mp h))]
      · rw [hz j, Finsupp.single_eq_of_ne (by
          intro h; have := congr_arg Fin.val h; simp at this; omega)]
    · rfl
    · rfl

private theorem tateEval_embedLeft {K : Type u} [NormedField K] [IsUltrametricDist K]
    [CompleteSpace K] {d e : ℕ} (f : TateAlgebraO K d)
    (x : Fin d → unitDiskSubring K) (y : Fin e → unitDiskSubring K) :
    tateEval (embedLeft (e := e) f) (fun k => ((Fin.addCases x y k : unitDiskSubring K) : K)) =
      tateEval f (fun i => (x i : K)) := by
  let liftIdx (J : Fin d →₀ ℕ) : Fin (d + e) →₀ ℕ :=
    Finsupp.equivFunOnFinite.symm (Fin.addCases (fun i => J i) (fun _ => 0))
  unfold tateEval
  have hinj : Function.Injective liftIdx := fun J₁ J₂ h => by
    ext i; simpa [liftIdx] using congr_arg (fun a : Fin (d + e) →₀ ℕ => a (Fin.castAdd e i)) h
  have houtside : ∀ I : Fin (d + e) →₀ ℕ, I ∉ Set.range liftIdx →
      (embedLeft (e := e) f).coeff I *
        ∏ k : Fin (d + e), ((Fin.addCases x y k : unitDiskSubring K) : K) ^ (I k) = 0 := by
    intro I hI
    have hnz : ¬ ∀ j : Fin e, I (Fin.natAdd d j) = 0 := fun hz => by
      apply hI
      refine ⟨Finsupp.equivFunOnFinite.symm fun i => I (Fin.castAdd e i), ?_⟩
      ext k; refine Fin.addCases (fun i => by simp [liftIdx]) (fun j => by simp [liftIdx, hz j]) k
    change (if ∀ j : Fin e, I (Fin.natAdd d j) = 0 then _ else 0) * _ = 0
    rw [if_neg hnz, zero_mul]
  rw [← hinj.tsum_eq (fun I hI => by by_contra hnot; exact hI (houtside I hnot))]
  refine tsum_congr fun J => ?_
  have hz : ∀ j : Fin e, liftIdx J (Fin.natAdd d j) = 0 := fun j => by simp [liftIdx]
  have hp : (Finsupp.equivFunOnFinite.symm fun i => liftIdx J (Fin.castAdd e i)) = J := by
    ext i; simp [liftIdx]
  have hcoeff : (embedLeft (e := e) f).coeff (liftIdx J) = f.coeff J := by
    change (if ∀ j : Fin e, liftIdx J (Fin.natAdd d j) = 0
        then f.coeff (Finsupp.equivFunOnFinite.symm fun i => liftIdx J (Fin.castAdd e i))
        else 0) = f.coeff J
    rw [if_pos hz, hp]
  rw [hcoeff]
  congr 1
  rw [Fin.prod_univ_add]
  have h1 : ∏ i : Fin d, ((Fin.addCases x y (Fin.castAdd e i) : unitDiskSubring K) : K) ^
      (liftIdx J (Fin.castAdd e i)) = ∏ i : Fin d, (x i : K) ^ (J i) :=
    Finset.prod_congr rfl fun i _ => by simp [liftIdx]
  have h2 : ∏ j : Fin e, ((Fin.addCases x y (Fin.natAdd d j) : unitDiskSubring K) : K) ^
      (liftIdx J (Fin.natAdd d j)) = 1 :=
    Finset.prod_eq_one fun j _ => by simp [hz j]
  rw [h1, h2, mul_one]

/-- Generic free-locus and non-zerodivisor-inversion lemma over a domain `A`. -/
private theorem exists_free_locus {A M : Type u} [CommRing A] [IsDomain A]
    [CommRing M] [Nontrivial M] [Algebra A M]
    (htf : ∀ (a : A) (x : M), a ≠ 0 → a • x = 0 → x = 0)
    {q : ℕ} (gen : Fin q → M)
    (hgen : ∀ x : M, ∃ c : Fin q → A, x = ∑ i : Fin q, c i • gen i)
    (f0 : M) (hf0 : ∀ x : M, f0 * x = 0 → x = 0) :
    ∃ (B : Finset (Fin q)) (c d : A) (w : M),
      B.Nonempty ∧ c ≠ 0 ∧ d ≠ 0 ∧
      LinearIndependent A (fun i : B => gen i.1) ∧
      (∀ x : M, ∃ a : B → A, c • x = ∑ i : B, a i • gen i.1) ∧
      f0 * w = (c * d) • (1 : M) := by
  classical
  let Sind : Finset (Finset (Fin q)) :=
    Finset.univ.filter fun B => LinearIndependent A (fun i : B => gen i.1)
  have hempty : (∅ : Finset (Fin q)) ∈ Sind := by
    rw [Finset.mem_filter]
    exact ⟨Finset.mem_univ _, linearIndependent_empty_type⟩
  obtain ⟨B, hB_mem, hB_max⟩ := Finset.exists_max_image Sind Finset.card ⟨∅, hempty⟩
  have hB_ind : LinearIndependent A (fun i : B => gen i.1) := (Finset.mem_filter.mp hB_mem).2
  have hB_ne : B.Nonempty := by
    by_contra hB0
    rw [Finset.not_nonempty_iff_eq_empty] at hB0
    have hgen0 : ∀ j : Fin q, gen j = 0 := by
      intro j
      have hnot : ({j} : Finset (Fin q)) ∉ Sind := by
        intro hm
        have hle := hB_max {j} hm
        rw [hB0, Finset.card_empty, Finset.card_singleton] at hle
        omega
      have hdep : ¬ LinearIndependent A (fun i : ({j} : Finset (Fin q)) => gen i.1) := by
        intro hind; exact hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hind⟩)
      rw [Fintype.not_linearIndependent_iff] at hdep
      obtain ⟨coef, hsum, ⟨i₀, hi₀⟩⟩ := hdep
      have heq : coef i₀ • gen j = 0 := by
        have huniq : ∀ x : ({j} : Finset (Fin q)), x = i₀ := fun x =>
          Subtype.ext (by
            have hx := Finset.mem_singleton.mp x.2
            have hi := Finset.mem_singleton.mp i₀.2
            rw [hx, hi])
        have hsingle : ∑ i : ({j} : Finset (Fin q)), coef i • gen i.1 = coef i₀ • gen i₀.1 :=
          Finset.sum_eq_single i₀ (fun x _ hx => absurd (huniq x) hx)
            (fun h => absurd (Finset.mem_univ _) h)
        rw [hsingle, Finset.mem_singleton.mp i₀.2] at hsum
        exact hsum
      exact htf (coef i₀) (gen j) hi₀ heq
    obtain ⟨c1, hc1⟩ := hgen 1
    have h10 : (1 : M) = 0 := by
      rw [hc1]
      exact Finset.sum_eq_zero fun j _ => by rw [hgen0 j, smul_zero]
    exact one_ne_zero h10
  have hdep_each : ∀ j : Fin q, j ∉ B →
      ∃ (cj : A) (aj : B → A), cj ≠ 0 ∧ cj • gen j = ∑ i : B, aj i • gen i.1 := by
    intro j hj
    let B' : Finset (Fin q) := insert j B
    have hnot : B' ∉ Sind := by
      intro hm
      have hle := hB_max B' hm
      rw [Finset.card_insert_of_notMem hj] at hle
      omega
    have hdep : ¬ LinearIndependent A (fun i : B' => gen i.1) := by
      intro hind; exact hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hind⟩)
    rw [Fintype.not_linearIndependent_iff] at hdep
    obtain ⟨coef, hsum, ⟨i₀, hi₀⟩⟩ := hdep
    let jIdx : B' := ⟨j, Finset.mem_insert_self j B⟩
    have hsplit : ∑ x : B', coef x • gen x.1 =
        coef jIdx • gen j + ∑ i : B, coef ⟨i.1, Finset.mem_insert_of_mem i.2⟩ • gen i.1 := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ jIdx)]
      congr 1
      refine Finset.sum_bij (fun x hx => ⟨x.1, by
        have hx' := Finset.mem_insert.mp x.2
        rcases hx' with hxj | h
        · exfalso; exact (Finset.mem_erase.mp hx).1 (Subtype.ext hxj)
        · exact h⟩) ?_ ?_ ?_ ?_
      · intro _ _; exact Finset.mem_univ _
      · intro x₁ _ x₂ _ h; exact Subtype.ext (congr_arg (Subtype.val : B → Fin q) h)
      · intro i _
        refine ⟨⟨i.1, Finset.mem_insert_of_mem i.2⟩,
          Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩, rfl⟩
        intro heq
        have hval : i.1 = j := congr_arg Subtype.val heq
        exact hj (hval ▸ i.2)
      · intro _ _; rfl
    rw [hsplit] at hsum
    have hcj_ne : coef jIdx ≠ 0 := by
      intro h0
      rw [h0, zero_smul, zero_add] at hsum
      have hall0 := Fintype.linearIndependent_iff.mp hB_ind
        (fun i : B => coef ⟨i.1, Finset.mem_insert_of_mem i.2⟩) hsum
      rcases Finset.mem_insert.mp i₀.2 with hi0_eq | hi0_mem
      · apply hi₀; have : i₀ = jIdx := Subtype.ext hi0_eq; rw [this, h0]
      · exact hi₀ (hall0 ⟨i₀.1, hi0_mem⟩)
    refine ⟨coef jIdx, fun i => -coef ⟨i.1, Finset.mem_insert_of_mem i.2⟩, hcj_ne, ?_⟩
    simp only [neg_smul, Finset.sum_neg_distrib]
    exact eq_neg_of_add_eq_zero_left hsum
  let rest : Finset (Fin q) := Finset.univ.filter (· ∉ B)
  have hchoose : ∀ j : Fin q, ∃ (cj : A) (aj : B → A),
      cj ≠ 0 ∧ cj • gen j = ∑ i : B, aj i • gen i.1 := by
    intro j
    by_cases hj : j ∈ B
    · refine ⟨1, fun i => if i.1 = j then 1 else 0, one_ne_zero, ?_⟩
      rw [one_smul, Finset.sum_eq_single ⟨j, hj⟩]
      · simp
      · intro i _ hi; dsimp only; rw [if_neg (fun heq => hi (Subtype.ext heq)), zero_smul]
      · intro hnot; exact absurd (Finset.mem_univ _) hnot
    · exact hdep_each j hj
  choose cj aj hcj_ne hcj_eq using hchoose
  let c : A := ∏ j : Fin q, cj j
  have hc_ne : c ≠ 0 := Finset.prod_ne_zero_iff.mpr fun j _ => hcj_ne j
  have hc_gen : ∀ j : Fin q, ∃ bj : B → A, c • gen j = ∑ i : B, bj i • gen i.1 := fun j => by
    let p : A := ∏ k ∈ Finset.univ.erase j, cj k
    have hc_eq : c = p * cj j := by
      dsimp only [c, p]
      rw [mul_comm, Finset.mul_prod_erase _ _ (Finset.mem_univ j)]
    refine ⟨fun i => p * aj j i, ?_⟩
    rw [hc_eq, mul_smul, hcj_eq j, Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ => by rw [mul_smul]
  choose bj hbj using hc_gen
  have hc_span : ∀ x : M, ∃ a : B → A, c • x = ∑ i : B, a i • gen i.1 := fun x => by
    obtain ⟨α, hα⟩ := hgen x
    refine ⟨fun i => ∑ j : Fin q, α j * bj j i, ?_⟩
    rw [hα, Finset.smul_sum]
    have h1 : ∀ j : Fin q, c • (α j • gen j) = ∑ i : B, (α j * bj j i) • gen i.1 := fun j => by
      rw [smul_comm, hbj j, Finset.smul_sum]
      refine Finset.sum_congr rfl fun i _ => by rw [mul_smul]
    simp_rw [h1, Finset.sum_smul]
    exact Finset.sum_comm
  have hmat : ∀ i : B, ∃ col : B → A, c • (f0 * gen i.1) = ∑ k : B, col k • gen k.1 :=
    fun i => hc_span (f0 * gen i.1)
  choose Pcol hPcol using hmat
  let P : Matrix B B A := fun k i => Pcol i k
  have hdet_ne : P.det ≠ 0 := by
    intro hdet0
    obtain ⟨v, hv_ne, hv_zero⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet0
    let x : M := ∑ i : B, v i • gen i.1
    have hx_ne : x ≠ 0 := by
      intro hx0
      apply hv_ne
      funext i
      exact Fintype.linearIndependent_iff.mp hB_ind v hx0 i
    have hcfx : c • (f0 * x) = 0 := by
      have h1 : c • (f0 * x) = ∑ i : B, v i • (c • (f0 * gen i.1)) := by
        dsimp only [x]
        rw [Finset.mul_sum, Finset.smul_sum]
        refine Finset.sum_congr rfl fun i _ => by
          rw [Algebra.mul_smul_comm, smul_comm]
      rw [h1]
      simp_rw [hPcol, Finset.smul_sum, smul_smul]
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun k _ => ?_
      have hk0 : (P.mulVec v) k = 0 := congr_fun hv_zero k
      simp only [Matrix.mulVec, dotProduct, P] at hk0
      rw [← Finset.sum_smul]
      have hcomm : ∑ i : B, v i * Pcol i k = ∑ i : B, Pcol i k * v i :=
        Finset.sum_congr rfl fun i _ => mul_comm _ _
      rw [hcomm, hk0, zero_smul]
    exact hx_ne (hf0 x (htf c (f0 * x) hc_ne hcfx))
  obtain ⟨a1, ha1⟩ := hc_span 1
  let w : M := ∑ j : B, a1 j • ∑ i : B, P.adjugate i j • (c • gen i.1)
  refine ⟨B, c, P.det, w, hB_ne, hc_ne, hdet_ne, hB_ind, hc_span, ?_⟩
  have hcol_inv : ∀ j : B,
      f0 * (∑ i : B, P.adjugate i j • (c • gen i.1)) = P.det • gen j.1 := fun j => by
    rw [Finset.mul_sum]
    have h1 : ∀ i : B, f0 * (P.adjugate i j • (c • gen i.1)) =
        ∑ k : B, (P k i * P.adjugate i j) • gen k.1 := fun i => by
      rw [Algebra.mul_smul_comm, Algebra.mul_smul_comm, hPcol i, Finset.smul_sum]
      refine Finset.sum_congr rfl fun k _ => by rw [smul_smul, mul_comm]
    simp_rw [h1]
    rw [Finset.sum_comm]
    have h2 : ∀ k : B, ∑ i : B, (P k i * P.adjugate i j) • gen k.1 =
        ((P * P.adjugate) k j) • gen k.1 := fun k => by
      rw [← Finset.sum_smul, Matrix.mul_apply]
    simp_rw [h2, Matrix.mul_adjugate, Matrix.smul_apply, Matrix.one_apply]
    rw [Finset.sum_eq_single j]
    · simp
    · intro k _ hk; rw [if_neg hk, smul_zero, zero_smul]
    · intro hnot; exact absurd (Finset.mem_univ j) hnot
  dsimp only [w]
  rw [Finset.mul_sum]
  have hsum : ∑ j : B, f0 * (a1 j • ∑ i : B, P.adjugate i j • (c • gen i.1)) =
      P.det • ∑ j : B, a1 j • gen j.1 := by
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Algebra.mul_smul_comm, hcol_inv j, smul_comm]
  rw [hsum, ← ha1, smul_smul, mul_comm]

/-- Helper: given a finite `K`-basis of a `K`-algebra `A`, every `a : A` satisfies a monic
polynomial over `K`. -/
private theorem exists_monic_annihilator_of_basis {K : Type u} [Field K]
    {A : Type u} [CommRing A] [Algebra K A] {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : Module.Basis ι K A) (a : A) :
    ∃ p : Polynomial K, p.Monic ∧ Polynomial.aeval a p = 0 := by
  have _ : Module.Finite K A := Module.Finite.of_basis b
  have _ : Module.Free K A := Module.Free.of_basis b
  let f : A →ₗ[K] A := Algebra.lmul K A a
  refine ⟨f.charpoly, LinearMap.charpoly_monic f, ?_⟩
  rw [← aeval_lmul_one a f.charpoly, LinearMap.aeval_self_charpoly f, LinearMap.zero_apply]

/-- Helper: `span K` closure of products of finitely many elements each in a finite-degree span. -/
private theorem prod_pow_mem_span_box {K : Type u} [Field K] {A : Type*} [CommRing A]
    [Algebra K A] {d L : ℕ} (x : Fin d → A)
    (hx : ∀ (j : Fin d) (k : ℕ),
      x j ^ k ∈ Submodule.span K (Set.range (fun i : Fin L => x j ^ i.val)))
    (I : Fin d →₀ ℕ) :
    ∏ j : Fin d, x j ^ (I j) ∈
      Submodule.span K (Set.range (fun e : Fin d → Fin L => ∏ j : Fin d, x j ^ (e j).val)) := by
  classical
  have hstep : ∀ (s : Finset (Fin d)),
      ∏ j ∈ s, x j ^ (I j) ∈ Submodule.span K
        (Set.range (fun e : Fin d → Fin L => ∏ j ∈ s, x j ^ (e j).val)) := by
    intro s
    refine Finset.induction_on s ?_ ?_
    · by_cases hL : 0 < L
      · exact Submodule.subset_span ⟨fun _ => ⟨0, hL⟩, by simp⟩
      · -- If L = 0 then hx j 0 gives 1 ∈ span ∅ = ⊥, impossible unless d = 0!
        have hL0 : L = 0 := by omega
        by_cases hd : 0 < d
        · have h0 := hx ⟨0, hd⟩ 0
          rw [pow_zero] at h0
          have hbot : Submodule.span K (Set.range (fun i : Fin L => x ⟨0, hd⟩ ^ i.val)) = ⊥ := by
            subst hL0; simp
          rw [hbot, Submodule.mem_bot] at h0
          simp [h0]
        · have hd0 : d = 0 := by omega
          subst hd0
          exact Submodule.subset_span ⟨Fin.elim0, by simp⟩
    · intro j t hj iht
      rw [Finset.prod_insert hj]
      have hxj := hx j (I j)
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hxj
      · rintro _ ⟨i, rfl⟩
        refine Submodule.span_induction ?_ ?_ ?_ ?_ iht
        · rintro _ ⟨e, rfl⟩
          refine Submodule.subset_span ⟨Function.update e j i, ?_⟩
          dsimp only
          rw [Finset.prod_insert hj, Function.update_self]
          congr 1
          refine Finset.prod_congr rfl fun k hk => ?_
          have hne : k ≠ j := fun heq => hj (heq ▸ hk)
          rw [Function.update_of_ne hne]
        · rw [mul_zero]; exact Submodule.zero_mem _
        · intro a b _ _ ha hb; rw [mul_add]; exact Submodule.add_mem _ ha hb
        · intro c a _ ha; rw [Algebra.mul_smul_comm]; exact Submodule.smul_mem _ c ha
      · rw [zero_mul]; exact Submodule.zero_mem _
      · intro a b _ _ ha hb; rw [add_mul]; exact Submodule.add_mem _ ha hb
      · intro c a _ ha; rw [Algebra.smul_mul_assoc]; exact Submodule.smul_mem _ c ha
  exact hstep Finset.univ

private theorem tate_torsion_free {K : Type u} [NormedField K] [IsUltrametricDist K] {r : ℕ}
    (c : unitDiskSubring K) (x : TateAlgebraO K r) (hc : c ≠ 0) (hcx : c • x = 0) : x = 0 := by
  refine tate_ext fun I => ?_
  have hI := congr_arg (fun a : TateAlgebraO K r => a.coeff I) hcx
  rw [Algebra.smul_def, tate_coeff_mul, Finset.sum_eq_single (0, I)] at hI
  · change (if (0 : Fin r →₀ ℕ) = 0 then (c : K) else 0) * x.coeff I = 0 at hI
    rw [if_pos rfl] at hI
    exact (mul_eq_zero.mp hI).resolve_left (fun h => hc (Subtype.ext h))
  · intro p hp hne
    rw [mem_antidiag_iff] at hp
    by_cases h0 : p.1 = 0
    · exfalso; apply hne; exact Prod.ext h0 (by rw [h0, zero_add] at hp; exact hp)
    · change (if p.1 = 0 then (c : K) else 0) * x.coeff p.2 = 0; simp [h0]
  · intro hnot; exact absurd (mem_antidiag_iff.mpr (zero_add I)) hnot

private theorem tate_shift_beta_smul {K : Type u} [NontriviallyNormedField K]
    [IsUltrametricDist K] [CompleteSpace K] {r : ℕ}
    (ϖ : unitDiskSubring K) (hϖ0 : 0 < ‖(ϖ : K)‖) (hϖ1 : ‖(ϖ : K)‖ < 1)
    (s₀ : Fin r → unitDiskSubring K) (c : unitDiskSubring K) (g : TateAlgebraO K r) :
    ((toLocK ϖ hϖ0 hϖ1 (TateAlgebraO K r)).comp (shiftEquiv (-s₀)).toRingHom) (c • g) =
      (c : K) • ((toLocK ϖ hϖ0 hϖ1 (TateAlgebraO K r)).comp (shiftEquiv (-s₀)).toRingHom) g := by
  change toLocK ϖ hϖ0 hϖ1 (TateAlgebraO K r)
      ((shiftEquiv (-s₀)) (algebraMap (unitDiskSubring K) _ c * g)) = _
  rw [map_mul, (shiftEquiv (-s₀)).commutes, map_mul, toLocK_algebraMap_O, ← Algebra.smul_def]
  rfl

private theorem tate_shift_beta_inv {K : Type u} [NontriviallyNormedField K]
    [IsUltrametricDist K] [CompleteSpace K] {r : ℕ}
    (ϖ : unitDiskSubring K) (hϖ0 : 0 < ‖(ϖ : K)‖) (hϖ1 : ‖(ϖ : K)‖ < 1)
    (s₀ : Fin r → unitDiskSubring K) (a : TateAlgebraO K r) :
    toLocK ϖ hϖ0 hϖ1 (TateAlgebraO K r) a =
      ((toLocK ϖ hϖ0 hϖ1 (TateAlgebraO K r)).comp (shiftEquiv (-s₀)).toRingHom)
        (shiftEquiv s₀ a) := by
  change toLocK ϖ hϖ0 hϖ1 (TateAlgebraO K r) a =
    toLocK ϖ hϖ0 hϖ1 (TateAlgebraO K r) (shiftEquiv (-s₀) (shiftEquiv s₀ a))
  have hinv : shiftEquiv (-s₀) (shiftEquiv s₀ a) = a := by
    change ((shiftMap (-s₀)).comp (shiftMap s₀)) a = a
    rw [shiftMap_comp, neg_add_cancel, shiftMap_zero, AlgHom.id_apply]
  rw [hinv]

private theorem tate_trunc_mod_pow {K : Type u} [NormedField K] [IsUltrametricDist K] {r : ℕ}
    (D : ℕ) (g : TateAlgebraO K r) :
    g - ∑ α ∈ degLe r D, (⟨g.coeff α, g.norm_le_one α⟩ : unitDiskSubring K) •
      tateMonomial α ∈ (tateMaxIdeal K r) ^ (D + 1) := by
  rw [mem_tateMaxIdeal_pow_iff]
  intro J hJ
  rw [tate_coeff_sub, tate_coeff_sum]
  have hsum : ∑ α ∈ degLe r D,
      ((⟨g.coeff α, g.norm_le_one α⟩ : unitDiskSubring K) • tateMonomial α).coeff J =
      ∑ α ∈ degLe r D, g.coeff α * (if J = α then (1 : K) else 0) :=
    Finset.sum_congr rfl fun α _ => by rw [tate_coeff_smul, coeff_tateMonomial]
  rw [hsum, Finset.sum_eq_single J]
  · simp
  · intro α _ hα; rw [if_neg (Ne.symm hα), mul_zero]
  · intro hnot; exact absurd (mem_degLe_iff.mpr (by omega)) hnot

private theorem tate_I_pow_mem_iff {K : Type u} [NontriviallyNormedField K]
    [IsUltrametricDist K] [CompleteSpace K] {r : ℕ}
    (ϖ : unitDiskSubring K) (hϖ0 : 0 < ‖(ϖ : K)‖) (hϖ1 : ‖(ϖ : K)‖ < 1)
    (s₀ : Fin r → unitDiskSubring K) (N : ℕ) (f : TateAlgebraO K r) :
    let β_U := (toLocK ϖ hϖ0 hϖ1 (TateAlgebraO K r)).comp (shiftEquiv (-s₀)).toRingHom
    β_U f ∈ Ideal.map β_U ((tateMaxIdeal K r) ^ N) ↔ f ∈ (tateMaxIdeal K r) ^ N := by
  intro β_U
  refine ⟨fun hf => ?_, fun hf => Ideal.mem_map_of_mem β_U hf⟩
  let A_S := LocK ϖ hϖ0 hϖ1 (TateAlgebraO K r)
  let J_N : Ideal A_S :=
    { carrier := {z : A_S | ∃ (g : TateAlgebraO K r) (k : ℕ),
        g ∈ (tateMaxIdeal K r) ^ N ∧ z = ((ϖ : K) ^ k)⁻¹ • β_U g}
      add_mem' := by
        rintro _ _ ⟨g₁, k₁, hg₁, rfl⟩ ⟨g₂, k₂, hg₂, rfl⟩
        let k := max k₁ k₂
        refine ⟨ϖ ^ (k - k₁) • g₁ + ϖ ^ (k - k₂) • g₂, k,
          Ideal.add_mem _ (Ideal.mul_mem_left _ _ hg₁) (Ideal.mul_mem_left _ _ hg₂), ?_⟩
        rw [map_add, tate_shift_beta_smul, tate_shift_beta_smul, SubmonoidClass.coe_pow,
          SubmonoidClass.coe_pow, smul_add, smul_smul, smul_smul]
        have hϖ_ne : (ϖ : K) ≠ 0 := norm_pos_iff.mp hϖ0
        have heq1 : ((ϖ : K) ^ k)⁻¹ * (ϖ : K) ^ (k - k₁) = ((ϖ : K) ^ k₁)⁻¹ := by
          have hk1 : (ϖ : K) ^ k = (ϖ : K) ^ (k - k₁) * (ϖ : K) ^ k₁ := by
            rw [← pow_add, Nat.sub_add_cancel (le_max_left _ _)]
          rw [hk1]; field_simp [hϖ_ne]
        have heq2 : ((ϖ : K) ^ k)⁻¹ * (ϖ : K) ^ (k - k₂) = ((ϖ : K) ^ k₂)⁻¹ := by
          have hk2 : (ϖ : K) ^ k = (ϖ : K) ^ (k - k₂) * (ϖ : K) ^ k₂ := by
            rw [← pow_add, Nat.sub_add_cancel (le_max_right _ _)]
          rw [hk2]; field_simp [hϖ_ne]
        rw [heq1, heq2]
      zero_mem' := ⟨0, 0, Ideal.zero_mem _, by simp⟩
      smul_mem' := by
        rintro z _ ⟨g, k, hg, rfl⟩
        obtain ⟨a, j, rfl⟩ := locK_surj ϖ hϖ0 hϖ1 (TateAlgebraO K r) z
        refine ⟨shiftEquiv s₀ a * g, j + k, Ideal.mul_mem_left _ _ hg, ?_⟩
        rw [smul_eq_mul, tate_shift_beta_inv ϖ hϖ0 hϖ1 s₀ a, map_mul,
          Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_smul, pow_add, mul_inv] }
  have hle : Ideal.map β_U ((tateMaxIdeal K r) ^ N) ≤ J_N := by
    rw [Ideal.map_le_iff_le_comap]
    intro g hg; exact ⟨g, 0, hg, by simp⟩
  obtain ⟨g, k, hg, hfg⟩ := hle hf
  have hmul : β_U (ϖ ^ k • f) = β_U g := by
    rw [tate_shift_beta_smul, SubmonoidClass.coe_pow, hfg, smul_smul,
      mul_inv_cancel₀ (pow_ne_zero k (norm_pos_iff.mp hϖ0)), one_smul]
  have hsub0 : toLocK ϖ hϖ0 hϖ1 (TateAlgebraO K r) (shiftEquiv (-s₀) (ϖ ^ k • f - g)) = 0 := by
    rw [map_sub, map_sub]; exact sub_eq_zero.mpr hmul
  have heq : ϖ ^ k • f = g := sub_eq_zero.mp ((shiftEquiv (-s₀)).injective (by
    rw [map_zero]
    exact (toLocK_eq_zero_iff ϖ hϖ0 hϖ1 _ tate_torsion_free _).mp hsub0))
  rw [mem_tateMaxIdeal_pow_iff] at hg ⊢
  intro J hJ
  have hJ0 := hg J hJ
  rw [← heq, Algebra.smul_def, tate_coeff_mul, Finset.sum_eq_single (0, J)] at hJ0
  · change (if (0 : Fin r →₀ ℕ) = 0 then ((ϖ ^ k : unitDiskSubring K) : K) else 0) *
        f.coeff J = 0 at hJ0
    rw [if_pos rfl, SubmonoidClass.coe_pow] at hJ0
    exact (mul_eq_zero.mp hJ0).resolve_left (pow_ne_zero k (norm_pos_iff.mp hϖ0))
  · intro p hp hne
    rw [mem_antidiag_iff] at hp
    by_cases h0 : p.1 = 0
    · exfalso; apply hne; exact Prod.ext h0 (by rw [h0, zero_add] at hp; exact hp)
    · change (if p.1 = 0 then ((ϖ ^ k : unitDiskSubring K) : K) else 0) * f.coeff p.2 = 0
      simp [h0]
  · intro hnot; exact absurd (mem_antidiag_iff.mpr (zero_add J)) hnot

private theorem tate_unit_mod_I_pow {K : Type u} [NontriviallyNormedField K]
    [IsUltrametricDist K] [CompleteSpace K] {r : ℕ}
    (ϖ : unitDiskSubring K) (hϖ0 : 0 < ‖(ϖ : K)‖) (hϖ1 : ‖(ϖ : K)‖ < 1)
    (s₀ : Fin r → unitDiskSubring K) (N : ℕ) (g : TateAlgebraO K r)
    (hg : tateEval g (fun i => (s₀ i : K)) ≠ 0) :
    let β_U := (toLocK ϖ hϖ0 hϖ1 (TateAlgebraO K r)).comp (shiftEquiv (-s₀)).toRingHom
    ∃ u : LocK ϖ hϖ0 hϖ1 (TateAlgebraO K r),
      toLocK ϖ hϖ0 hϖ1 (TateAlgebraO K r) g * u - 1 ∈
        Ideal.map β_U ((tateMaxIdeal K r) ^ N) := by
  intro β_U
  let A_S := LocK ϖ hϖ0 hϖ1 (TateAlgebraO K r)
  let g' := shiftEquiv s₀ g
  let c₀ : K := g'.coeff 0
  have hc₀_ne : c₀ ≠ 0 := by
    dsimp only [c₀, g']
    change (shiftMap s₀ g).coeff 0 ≠ 0
    rwa [shiftMap_coeff_zero]
  let cO : unitDiskSubring K := ⟨c₀, g'.norm_le_one 0⟩
  let v : TateAlgebraO K r := algebraMap (unitDiskSubring K) _ cO - g'
  have hv_mem : v ∈ tateMaxIdeal K r := by
    have h1 := mem_tateMaxIdeal_pow_iff (K := K) (r := r) 1 v
    rw [pow_one] at h1
    refine h1.mpr fun J hJ => ?_
    have hJ0 : J = 0 := by
      ext i; have := apply_le_totalDeg J i; rw [Finsupp.zero_apply]; omega
    subst hJ0
    rw [tate_coeff_sub]
    change (if (0 : Fin r →₀ ℕ) = 0 then c₀ else 0) - g'.coeff 0 = 0
    simp [c₀]
  have hg'_split : β_U g' = c₀ • (1 - c₀⁻¹ • β_U v) := by
    have hsub : β_U v = c₀ • (1 : A_S) - β_U g' := by
      dsimp only [v]
      rw [map_sub]
      have h1 : β_U (algebraMap (unitDiskSubring K) (TateAlgebraO K r) cO) = c₀ • (1 : A_S) := by
        change toLocK ϖ hϖ0 hϖ1 (TateAlgebraO K r)
          ((shiftEquiv (-s₀)) (algebraMap (unitDiskSubring K) _ cO)) = c₀ • (1 : A_S)
        rw [(shiftEquiv (-s₀)).commutes, toLocK_algebraMap_O, Algebra.smul_def, mul_one]
      rw [h1]
    rw [smul_sub, smul_smul, mul_inv_cancel₀ hc₀_ne, one_smul, hsub]
    abel
  let u : A_S := c₀⁻¹ • ∑ t ∈ Finset.range N, (c₀⁻¹ • β_U v) ^ t
  refine ⟨u, ?_⟩
  rw [tate_shift_beta_inv ϖ hϖ0 hϖ1 s₀ g, hg'_split]
  have hgeom : (1 - c₀⁻¹ • β_U v) * (∑ t ∈ Finset.range N, (c₀⁻¹ • β_U v) ^ t) =
      1 - (c₀⁻¹ • β_U v) ^ N := by
    have := mul_geom_sum (c₀⁻¹ • β_U v) N
    linear_combination -this
  have hprod : c₀ • (1 - c₀⁻¹ • β_U v) * u - 1 = -((c₀⁻¹ • β_U v) ^ N) := by
    dsimp only [u]
    rw [Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_smul, mul_inv_cancel₀ hc₀_ne,
      one_smul, hgeom]
    ring
  rw [hprod, smul_pow, ← map_pow]
  exact neg_mem (Ideal.mul_mem_left _ (algebraMap K A_S (c₀⁻¹ ^ N))
    (Ideal.mem_map_of_mem β_U (Ideal.pow_mem_pow hv_mem N)))

/-- Modular `K`-basis builder for `Mbar ⧸ Ideal.map φbar (I_pow (D + 1))`
without `algAS` diamonds. -/
private theorem quotient_basis_of_free_locus {K : Type u} [NontriviallyNormedField K]
    [IsUltrametricDist K] [CompleteSpace K] {r q : ℕ}
    (ϖ : unitDiskSubring K) (hϖ0 : 0 < ‖(ϖ : K)‖) (hϖ1 : ‖(ϖ : K)‖ < 1)
    (s₀ : Fin r → unitDiskSubring K)
    {Mbar : Type u} [CommRing Mbar] [Algebra K Mbar]
    (φbar : LocK ϖ hϖ0 hϖ1 (TateAlgebraO K r) →ₐ[K] Mbar)
    (B : Finset (Fin q)) (genM : Fin q → Mbar)
    (cA : LocK ϖ hϖ0 hϖ1 (TateAlgebraO K r))
    (hB_ind : ∀ v : B → LocK ϖ hϖ0 hϖ1 (TateAlgebraO K r),
      ∑ i : B, φbar (v i) * genM i.1 = 0 → ∀ i : B, v i = 0)
    (hcA_span : ∀ x : Mbar, ∃ a : B → LocK ϖ hϖ0 hϖ1 (TateAlgebraO K r),
      φbar cA * x = ∑ i : B, φbar (a i) * genM i.1)
    (D : ℕ)
    (cInv : LocK ϖ hϖ0 hϖ1 (TateAlgebraO K r))
    (hcInv : cA * cInv - 1 ∈
      Ideal.map ((toLocK ϖ hϖ0 hϖ1 (TateAlgebraO K r)).comp (shiftEquiv (-s₀)).toRingHom)
        ((tateMaxIdeal K r) ^ (D + 1))) :
    let β_U := (toLocK ϖ hϖ0 hϖ1 (TateAlgebraO K r)).comp (shiftEquiv (-s₀)).toRingHom
    let J_M := Ideal.map φbar.toRingHom (Ideal.map β_U ((tateMaxIdeal K r) ^ (D + 1)))
    let mkE : Mbar →ₐ[K] (Mbar ⧸ J_M) := Ideal.Quotient.mkₐ K J_M
    let bE : degLe r D × B → (Mbar ⧸ J_M) :=
      fun p => mkE (φbar (β_U (tateMonomial p.1.1)) * genM p.2.1)
    LinearIndependent K bE ∧ Submodule.span K (Set.range bE) = ⊤ := by
  classical
  intro β_U J_M mkE bE
  let A_S := LocK ϖ hϖ0 hϖ1 (TateAlgebraO K r)
  let I_N : Ideal A_S := Ideal.map β_U ((tateMaxIdeal K r) ^ (D + 1))
  have hc_JM : ∀ z ∈ J_M, ∃ a : B → A_S,
      (∀ i : B, a i ∈ I_N) ∧ φbar cA * z = ∑ i : B, φbar (a i) * genM i.1 := by
    intro z hz
    rw [show J_M = Submodule.span Mbar (φbar.toRingHom '' (I_N : Set A_S)) from rfl,
      Submodule.mem_span_set] at hz
    obtain ⟨f, hf_supp, hfz⟩ := hz
    have hterm : ∀ t : Mbar, t ∈ f.support →
        ∃ a : B → A_S, (∀ i : B, a i ∈ I_N) ∧
          φbar cA * (f t * t) = ∑ i : B, φbar (a i) * genM i.1 := by
      intro t ht
      obtain ⟨u, hu, rfl⟩ := hf_supp ht
      obtain ⟨a, ha⟩ := hcA_span (f (φbar u))
      refine ⟨fun i => a i * u, fun i => Ideal.mul_mem_left _ _ hu, ?_⟩
      calc φbar cA * (f (φbar u) * φbar u)
          = (φbar cA * f (φbar u)) * φbar u := by ring
        _ = (∑ i : B, φbar (a i) * genM i.1) * φbar u := by rw [ha]
        _ = ∑ i : B, φbar (a i * u) * genM i.1 := by
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun i _ => by rw [map_mul]; ring
    choose aT haT_mem haT_eq using hterm
    refine ⟨fun i => ∑ t ∈ f.support.attach, aT t.1 t.2 i,
      fun i => Ideal.sum_mem _ fun t _ => haT_mem t.1 t.2 i, ?_⟩
    rw [← hfz]
    change φbar cA * (∑ t ∈ f.support, f t * t) = _
    rw [Finset.mul_sum, ← Finset.sum_attach f.support]
    have h1 : ∑ t ∈ f.support.attach, φbar cA * (f t.1 * t.1) =
        ∑ t ∈ f.support.attach, ∑ i : B, φbar (aT t.1 t.2 i) * genM i.1 :=
      Finset.sum_congr rfl fun t _ => haT_eq t.1 t.2
    rw [h1, Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => by rw [map_sum, Finset.sum_mul]
  refine ⟨?_, ?_⟩
  · -- Linear independence of `bE` over `K`
    rw [Fintype.linearIndependent_iff]
    intro lam hlam
    have hmem_JM : ∑ i : B, φbar (∑ α : degLe r D,
        lam (α, i) • β_U (tateMonomial α.1)) * genM i.1 ∈ J_M := by
      rw [← Ideal.Quotient.eq_zero_iff_mem]
      change mkE (∑ i : B, φbar (∑ α : degLe r D,
        lam (α, i) • β_U (tateMonomial α.1)) * genM i.1) = 0
      rw [map_sum]
      have h1 : ∑ i : B, mkE (φbar (∑ α : degLe r D,
          lam (α, i) • β_U (tateMonomial α.1)) * genM i.1) =
          ∑ i : B, ∑ α : degLe r D, lam (α, i) • bE (α, i) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [map_sum, Finset.sum_mul, map_sum]
        refine Finset.sum_congr rfl fun α _ => ?_
        rw [map_smul, Algebra.smul_mul_assoc, map_smul]
      rw [h1, Finset.sum_comm, ← Fintype.sum_prod_type']
      exact hlam
    obtain ⟨a, ha_mem, ha_eq⟩ := hc_JM _ hmem_JM
    have hcomb : ∑ i : B, φbar (cA * (∑ α : degLe r D,
        lam (α, i) • β_U (tateMonomial α.1)) - a i) * genM i.1 = 0 := by
      have hmul_sum : φbar cA * ∑ i : B, φbar (∑ α : degLe r D,
          lam (α, i) • β_U (tateMonomial α.1)) * genM i.1 =
          ∑ i : B, φbar (cA * ∑ α : degLe r D,
            lam (α, i) • β_U (tateMonomial α.1)) * genM i.1 := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => by rw [map_mul, mul_assoc]
      simp_rw [map_sub, sub_mul, Finset.sum_sub_distrib, ← hmul_sum, ha_eq, sub_self]
    have hall := hB_ind _ hcomb
    rintro ⟨α₀, i₀⟩
    have hci : cA * (∑ α : degLe r D, lam (α, i₀) • β_U (tateMonomial α.1)) ∈ I_N := by
      rw [sub_eq_zero.mp (hall i₀)]; exact ha_mem i₀
    have hsum_mem : ∑ α : degLe r D, lam (α, i₀) • β_U (tateMonomial α.1) ∈ I_N := by
      let S := ∑ α : degLe r D, lam (α, i₀) • β_U (tateMonomial α.1)
      have hsplit : S = cInv * (cA * S) - (cA * cInv - 1) * S := by ring
      change S ∈ I_N
      rw [hsplit]
      exact Ideal.sub_mem _ (Ideal.mul_mem_left _ cInv hci) (Ideal.mul_mem_right S _ hcInv)
    have hpow_ex : ∀ α : degLe r D, ∃ k : ℕ, ‖(ϖ : K) ^ k * lam (α, i₀)‖ ≤ 1 :=
      fun α => exists_pow_mul_mem_unitDisk ϖ hϖ0 hϖ1 (lam (α, i₀))
    choose kα hkα using hpow_ex
    let k : ℕ := Finset.univ.sup kα
    have hk_all : ∀ α : degLe r D, ‖(ϖ : K) ^ k * lam (α, i₀)‖ ≤ 1 := fun α => by
      have hle : kα α ≤ k := Finset.le_sup (f := kα) (Finset.mem_univ α)
      have : (ϖ : K) ^ k * lam (α, i₀) =
          (ϖ : K) ^ (k - kα α) * ((ϖ : K) ^ (kα α) * lam (α, i₀)) := by
        rw [← mul_assoc, ← pow_add, Nat.sub_add_cancel hle]
      rw [this, norm_mul, norm_pow]
      exact mul_le_one₀ (pow_le_one₀ (norm_nonneg _) ϖ.2) (norm_nonneg _) (hkα α)
    let g_poly : TateAlgebraO K r :=
      ∑ α : degLe r D, (⟨(ϖ : K) ^ k * lam (α, i₀), hk_all α⟩ : unitDiskSubring K) •
        tateMonomial α.1
    have hg_mem : β_U g_poly ∈ I_N := by
      have hbg : β_U g_poly = ((ϖ : K) ^ k) •
          ∑ α : degLe r D, lam (α, i₀) • β_U (tateMonomial α.1) := by
        dsimp only [g_poly]
        rw [map_sum, Finset.smul_sum]
        refine Finset.sum_congr rfl fun α _ => by
          rw [tate_shift_beta_smul, smul_smul]
      rw [hbg, Algebra.smul_def]
      exact Ideal.mul_mem_left _ _ hsum_mem
    have hg_U : g_poly ∈ (tateMaxIdeal K r) ^ (D + 1) :=
      (tate_I_pow_mem_iff ϖ hϖ0 hϖ1 s₀ (D + 1) g_poly).mp hg_mem
    have hα₀_td : totalDeg α₀.1 < D + 1 := Nat.lt_succ_of_le (mem_degLe_iff.mp α₀.2)
    have hc0 := (mem_tateMaxIdeal_pow_iff (D + 1) g_poly).mp hg_U α₀.1 hα₀_td
    have hcoeff_g : g_poly.coeff α₀.1 = (ϖ : K) ^ k * lam (α₀, i₀) := by
      dsimp only [g_poly]
      rw [tate_coeff_sum]
      have hsum : ∑ α : degLe r D,
          ((⟨(ϖ : K) ^ k * lam (α, i₀), hk_all α⟩ : unitDiskSubring K) •
            tateMonomial α.1).coeff α₀.1 =
          ∑ α : degLe r D, ((ϖ : K) ^ k * lam (α, i₀)) * (if α₀.1 = α.1 then (1 : K) else 0) :=
        Finset.sum_congr rfl fun α _ => by rw [tate_coeff_smul, coeff_tateMonomial]
      rw [hsum, Finset.sum_eq_single α₀]
      · simp
      · intro α _ hne
        rw [if_neg (fun heq => hne (Subtype.ext heq.symm)), mul_zero]
      · intro hnot; exact absurd (Finset.mem_univ α₀) hnot
    rw [hcoeff_g] at hc0
    exact (mul_eq_zero.mp hc0).resolve_left (pow_ne_zero k (norm_pos_iff.mp hϖ0))
  · -- Spanning `Mbar ⧸ J_M` over `K`
    rw [eq_top_iff]
    intro z _
    obtain ⟨m, rfl⟩ := Ideal.Quotient.mk_surjective z
    obtain ⟨a, ha⟩ := hcA_span m
    have hm_eq : mkE m = ∑ i : B, mkE (φbar (cInv * a i) * genM i.1) := by
      have h1 : mkE (φbar (cA * cInv - 1) * m) = 0 :=
        Ideal.Quotient.eq_zero_iff_mem.mpr
          (Ideal.mul_mem_right m _ (Ideal.mem_map_of_mem φbar.toRingHom hcInv))
      have h2 : mkE m = mkE (φbar cInv * (φbar cA * m)) := by
        have : φbar cInv * (φbar cA * m) - m = φbar (cA * cInv - 1) * m := by
          rw [map_sub, map_mul, map_one]; ring
        have hsub : mkE (φbar cInv * (φbar cA * m)) - mkE m = 0 := by
          rw [← map_sub, this, h1]
        exact (sub_eq_zero.mp hsub).symm
      rw [h2, ha, Finset.mul_sum, map_sum]
      refine Finset.sum_congr rfl fun i _ => by rw [← mul_assoc, ← map_mul φbar]
    change mkE m ∈ Submodule.span K (Set.range bE)
    rw [hm_eq]
    refine Submodule.sum_mem _ fun i _ => ?_
    obtain ⟨f_raw, k, hf_eq⟩ := locK_surj ϖ hϖ0 hϖ1 (TateAlgebraO K r) (cInv * a i)
    let fU := shiftEquiv s₀ f_raw
    have hmod : mkE (φbar (β_U fU) * genM i.1) =
        ∑ α : degLe r D, fU.coeff α.1 • bE (α, i) := by
      have hdiff : β_U (fU - ∑ α ∈ degLe r D,
          (⟨fU.coeff α, fU.norm_le_one α⟩ : unitDiskSubring K) • tateMonomial α) ∈ I_N :=
        Ideal.mem_map_of_mem β_U (tate_trunc_mod_pow D fU)
      have hz0 : mkE (φbar (β_U (fU - ∑ α ∈ degLe r D,
          (⟨fU.coeff α, fU.norm_le_one α⟩ : unitDiskSubring K) • tateMonomial α)) * genM i.1) = 0 :=
        Ideal.Quotient.eq_zero_iff_mem.mpr
          (Ideal.mul_mem_right _ _ (Ideal.mem_map_of_mem φbar.toRingHom hdiff))
      rw [map_sub, map_sub, sub_mul, map_sub, sub_eq_zero] at hz0
      rw [hz0, map_sum, map_sum, Finset.sum_mul, map_sum, ← Finset.sum_coe_sort (degLe r D)]
      refine Finset.sum_congr rfl fun α _ => by
        rw [tate_shift_beta_smul, map_smul, Algebra.smul_mul_assoc, map_smul]
    rw [hf_eq, tate_shift_beta_inv ϖ hϖ0 hϖ1 s₀ f_raw, map_smul, Algebra.smul_mul_assoc,
      map_smul, hmod]
    refine Submodule.smul_mem _ _ (Submodule.sum_mem _ fun α _ => Submodule.smul_mem _ _ ?_)
    exact Submodule.subset_span ⟨(α, i), rfl⟩

/-- Key Dimension Bound `r ≤ d` for Tate Noether normalization of a graph quotient. -/
private theorem dim_bound_of_tate_graph {K : Type u} [NontriviallyNormedField K]
    [IsUltrametricDist K] [CompleteSpace K] {d r q : ℕ}
    (F : Fin (d + 2) → TateAlgebraO K d)
    {R : Type u} [CommRing R] [Algebra (unitDiskSubring K) R] [Nontrivial R]
    (π : TateAlgebraO K (d + (d + 1)) →ₐ[unitDiskSubring K] R)
    (hπ_surj : Function.Surjective π)
    (htf : ∀ (c : unitDiskSubring K) (x : R), c ≠ 0 → c • x = 0 → x = 0)
    (hF0_nzd : ∀ x : R, π (embedLeft (F 0)) * x = 0 → x = 0)
    (hgraph : ∀ j : Fin (d + 1),
      π (embedLeft (F 0)) * π (tateX (Fin.natAdd d j)) = π (embedLeft (F j.succ)))
    (φ : TateAlgebraO K r →ₐ[unitDiskSubring K] R)
    (hφ_inj : Function.Injective φ)
    (gen : Fin q → R)
    (hgen : ∀ x : R, ∃ c : Fin q → TateAlgebraO K r, x = ∑ i : Fin q, φ (c i) * gen i) :
    r ≤ d := by
  classical
  have _ : IsDomain (TateAlgebraO K r) := tate_isDomain r
  obtain ⟨ϖ_raw, hϖ0, hϖ1⟩ := exists_norm_pos_lt_one (K := K)
  let ϖ : unitDiskSubring K := ⟨ϖ_raw, hϖ1.le⟩
  let A_S := LocK ϖ hϖ0 hϖ1 (TateAlgebraO K r)
  let M_raw := LocK ϖ hϖ0 hϖ1 R
  let φ_K : A_S →ₐ[K] M_raw := locKMap ϖ hϖ0 hϖ1 φ
  have hϖ_tate_ne : algebraMap (unitDiskSubring K) (TateAlgebraO K r) ϖ ≠ 0 := by
    intro h0
    have hc := congr_arg (fun a : TateAlgebraO K r => a.coeff 0) h0
    change (if (0 : Fin r →₀ ℕ) = 0 then (ϖ : K) else 0) = 0 at hc
    rw [if_pos rfl] at hc
    exact (norm_pos_iff.mp hϖ0) hc
  have _ : IsDomain A_S := locK_isDomain ϖ hϖ0 hϖ1 (TateAlgebraO K r) hϖ_tate_ne
  have hφ_K_inj : Function.Injective φ_K := by
    rw [injective_iff_map_eq_zero]
    intro z hz
    obtain ⟨a, k, rfl⟩ := locK_surj ϖ hϖ0 hϖ1 (TateAlgebraO K r) z
    rw [map_smul, locKMap_toLocK] at hz
    have h1 : toLocK ϖ hϖ0 hϖ1 R (φ a) = 0 := by
      have := congr_arg (((ϖ : K) ^ k) • ·) hz
      rw [smul_smul, mul_inv_cancel₀ (pow_ne_zero k (norm_pos_iff.mp hϖ0)),
        one_smul, smul_zero] at this
      exact this
    have h2 : φ a = 0 := (toLocK_eq_zero_iff ϖ hϖ0 hϖ1 R htf (φ a)).mp h1
    have h3 : a = 0 := hφ_inj (by rw [h2, map_zero])
    rw [h3, map_zero, smul_zero]
  let T_tors : Ideal M_raw :=
    { carrier := {z : M_raw | ∃ a : A_S, a ≠ 0 ∧ φ_K a * z = 0}
      add_mem' := by
        rintro x y ⟨a₁, ha₁, hx⟩ ⟨a₂, ha₂, hy⟩
        refine ⟨a₁ * a₂, mul_ne_zero ha₁ ha₂, ?_⟩
        rw [map_mul, mul_add]
        have h1 : φ_K a₁ * φ_K a₂ * x = φ_K a₂ * (φ_K a₁ * x) := by ring
        have h2 : φ_K a₁ * φ_K a₂ * y = φ_K a₁ * (φ_K a₂ * y) := by ring
        rw [h1, h2, hx, hy, mul_zero, mul_zero, add_zero]
      zero_mem' := ⟨1, one_ne_zero, by simp⟩
      smul_mem' := by
        rintro c x ⟨a, ha, hx⟩
        exact ⟨a, ha, by rw [smul_eq_mul, mul_left_comm, hx, mul_zero]⟩ }
  let Mbar := M_raw ⧸ T_tors
  let qM : M_raw →ₐ[K] Mbar := Ideal.Quotient.mkₐ K T_tors
  let φbar : A_S →ₐ[K] Mbar := qM.comp φ_K
  let toMbar : R →+* Mbar := qM.toRingHom.comp (toLocK ϖ hϖ0 hϖ1 R)
  have hφbar_inj : Function.Injective φbar := by
    rw [injective_iff_map_eq_zero]
    intro a ha
    obtain ⟨b, hb, hba⟩ := Ideal.Quotient.eq_zero_iff_mem.mp ha
    change φ_K b * φ_K a = 0 at hba
    rw [← map_mul] at hba
    exact (mul_eq_zero.mp (hφ_K_inj (by rw [hba, map_zero]))).resolve_left hb
  have hMbar_nt : Nontrivial Mbar :=
    ⟨⟨0, 1, fun h => zero_ne_one (hφbar_inj (by rw [map_zero, map_one, h]))⟩⟩
  have hMbar_tf : ∀ (a : A_S) (x : Mbar), a ≠ 0 → φbar a * x = 0 → x = 0 := by
    intro a x ha hax
    obtain ⟨z, rfl⟩ := Ideal.Quotient.mk_surjective x
    obtain ⟨b, hb, hbaz⟩ := Ideal.Quotient.eq_zero_iff_mem.mp (show qM (φ_K a * z) = 0 by
      rw [map_mul]; exact hax)
    exact Ideal.Quotient.eq_zero_iff_mem.mpr
      ⟨b * a, mul_ne_zero hb ha, by rw [map_mul, mul_assoc]; exact hbaz⟩
  have hMbar_gen : ∀ x : Mbar, ∃ c : Fin q → A_S,
      x = ∑ i : Fin q, φbar (c i) * toMbar (gen i) := by
    intro x
    obtain ⟨z, rfl⟩ := Ideal.Quotient.mk_surjective x
    obtain ⟨r_el, k, rfl⟩ := locK_surj ϖ hϖ0 hϖ1 R z
    obtain ⟨cs, hcs⟩ := hgen r_el
    refine ⟨fun i => ((ϖ : K) ^ k)⁻¹ • toLocK ϖ hϖ0 hϖ1 (TateAlgebraO K r) (cs i), ?_⟩
    have h1 : toLocK ϖ hϖ0 hϖ1 R r_el =
        ∑ i : Fin q, φ_K (toLocK ϖ hϖ0 hϖ1 (TateAlgebraO K r) (cs i)) *
          toLocK ϖ hϖ0 hϖ1 R (gen i) := by
      rw [hcs, map_sum]
      refine Finset.sum_congr rfl fun i _ => by rw [map_mul, locKMap_toLocK]
    change qM (((ϖ : K) ^ k)⁻¹ • toLocK ϖ hϖ0 hϖ1 R r_el) = _
    rw [h1, map_smul, map_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ => by
      rw [map_mul, map_smul, Algebra.smul_mul_assoc]; rfl
  let f0 : Mbar := toMbar (π (embedLeft (F 0)))
  have hf0_nzd : ∀ x : Mbar, f0 * x = 0 → x = 0 := by
    intro x hfx
    obtain ⟨z, rfl⟩ := Ideal.Quotient.mk_surjective x
    obtain ⟨r_el, k, rfl⟩ := locK_surj ϖ hϖ0 hϖ1 R z
    obtain ⟨a, ha, haz⟩ := Ideal.Quotient.eq_zero_iff_mem.mp
      (show qM (toLocK ϖ hϖ0 hϖ1 R (π (embedLeft (F 0))) *
        (((ϖ : K) ^ k)⁻¹ • toLocK ϖ hϖ0 hϖ1 R r_el)) = 0 by rw [map_mul]; exact hfx)
    obtain ⟨aO, j, rfl⟩ := locK_surj ϖ hϖ0 hϖ1 (TateAlgebraO K r) a
    have haO_ne : aO ≠ 0 := fun h0 => ha (by rw [h0, map_zero, smul_zero])
    have hmul0 : toLocK ϖ hϖ0 hϖ1 R (φ aO * (π (embedLeft (F 0)) * r_el)) = 0 := by
      rw [map_mul, map_mul, ← locKMap_toLocK ϖ hϖ0 hϖ1 φ aO]
      have hscale : ((ϖ : K) ^ j * (ϖ : K) ^ k) •
          (φ_K (((ϖ : K) ^ j)⁻¹ • toLocK ϖ hϖ0 hϖ1 (TateAlgebraO K r) aO) *
            (toLocK ϖ hϖ0 hϖ1 R (π (embedLeft (F 0))) *
              (((ϖ : K) ^ k)⁻¹ • toLocK ϖ hϖ0 hϖ1 R r_el))) = 0 := by
        rw [haz, smul_zero]
      have hjne : ((ϖ : K) ^ j) ≠ 0 := pow_ne_zero j (norm_pos_iff.mp hϖ0)
      have hkne : ((ϖ : K) ^ k) ≠ 0 := pow_ne_zero k (norm_pos_iff.mp hϖ0)
      rw [map_smul, Algebra.smul_mul_assoc, Algebra.mul_smul_comm, Algebra.mul_smul_comm,
        smul_smul, smul_smul] at hscale
      have h1 : (ϖ : K) ^ j * (ϖ : K) ^ k * ((ϖ : K) ^ j)⁻¹ * ((ϖ : K) ^ k)⁻¹ = 1 := by
        field_simp [hjne, hkne]
      rw [h1, one_smul] at hscale
      exact hscale
    have hr0 : φ aO * (π (embedLeft (F 0)) * r_el) = 0 :=
      (toLocK_eq_zero_iff ϖ hϖ0 hϖ1 R htf _).mp hmul0
    have hr2 : φ aO * r_el = 0 := hF0_nzd _ (by linear_combination hr0)
    exact Ideal.Quotient.eq_zero_iff_mem.mpr
      ⟨toLocK ϖ hϖ0 hϖ1 (TateAlgebraO K r) aO,
        fun h0 => haO_ne ((toLocK_eq_zero_iff ϖ hϖ0 hϖ1 _ tate_torsion_free aO).mp h0),
        by rw [locKMap_toLocK, Algebra.mul_smul_comm, ← map_mul, hr2, map_zero, smul_zero]⟩
  -- Apply `exists_free_locus` over `A_S`
  let algAS : Algebra A_S Mbar := φbar.toRingHom.toAlgebra
  obtain ⟨B, cA, dA, wA, hB_ne, hcA_ne, hdA_ne, hB_ind_raw, hcA_span_raw, hfw_raw⟩ :=
    @exists_free_locus A_S Mbar _ inferInstance _ hMbar_nt algAS
      (fun a x ha hax => hMbar_tf a x ha hax)
      q (fun i => toMbar (gen i))
      (fun x => hMbar_gen x)
      f0 hf0_nzd
  have hB_ind : ∀ v : B → A_S, ∑ i : B, φbar (v i) * toMbar (gen i.1) = 0 → ∀ i : B, v i = 0 :=
    fun v hv => Fintype.linearIndependent_iff.mp hB_ind_raw v hv
  have hcA_span : ∀ x : Mbar, ∃ a : B → A_S,
      φbar cA * x = ∑ i : B, φbar (a i) * toMbar (gen i.1) := fun x => hcA_span_raw x
  have hfw : f0 * wA = φbar (cA * dA) := by
    have h := hfw_raw
    change f0 * wA = φbar (cA * dA) * 1 at h
    rwa [mul_one] at h
  -- Extract nonzero Δ₁, Δ₂ ∈ O⟨S⟩ and evaluation point s₀ ∈ O^r
  obtain ⟨Δ₁, k₁, hcA_eq⟩ := locK_surj ϖ hϖ0 hϖ1 (TateAlgebraO K r) cA
  obtain ⟨Δ₂, k₂, hdA_eq⟩ := locK_surj ϖ hϖ0 hϖ1 (TateAlgebraO K r) dA
  have hΔ₁_ne : Δ₁ ≠ 0 := fun h0 => hcA_ne (by rw [hcA_eq, h0, map_zero, smul_zero])
  have hΔ₂_ne : Δ₂ ≠ 0 := fun h0 => hdA_ne (by rw [hdA_eq, h0, map_zero, smul_zero])
  obtain ⟨s₀, hs₀⟩ := exists_eval_ne_zero (Δ₁ * Δ₂) (mul_ne_zero hΔ₁_ne hΔ₂_ne)
  rw [tateEval_mul] at hs₀
  have hΔ₁_s₀ : tateEval Δ₁ (fun i => (s₀ i : K)) ≠ 0 := left_ne_zero_of_mul hs₀
  have hΔ₂_s₀ : tateEval Δ₂ (fun i => (s₀ i : K)) ≠ 0 := right_ne_zero_of_mul hs₀
  let β_U : TateAlgebraO K r →+* A_S :=
    (toLocK ϖ hϖ0 hϖ1 (TateAlgebraO K r)).comp (shiftEquiv (-s₀)).toRingHom
  let I_pow (N : ℕ) : Ideal A_S := Ideal.map β_U ((tateMaxIdeal K r) ^ N)
  let J_M (N : ℕ) : Ideal Mbar := Ideal.map φbar.toRingHom (I_pow N)
  have hc_inv : ∀ N : ℕ, ∃ u : A_S, cA * u - 1 ∈ I_pow N := fun N => by
    obtain ⟨u₁, hu₁⟩ := tate_unit_mod_I_pow ϖ hϖ0 hϖ1 s₀ N Δ₁ hΔ₁_s₀
    refine ⟨((ϖ : K) ^ k₁) • u₁, ?_⟩
    rw [hcA_eq, Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_smul,
      inv_mul_cancel₀ (pow_ne_zero k₁ (norm_pos_iff.mp hϖ0)), one_smul]
    exact hu₁
  have hd_inv : ∀ N : ℕ, ∃ u : A_S, dA * u - 1 ∈ I_pow N := fun N => by
    obtain ⟨u₂, hu₂⟩ := tate_unit_mod_I_pow ϖ hϖ0 hϖ1 s₀ N Δ₂ hΔ₂_s₀
    refine ⟨((ϖ : K) ^ k₂) • u₂, ?_⟩
    rw [hdA_eq, Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_smul,
      inv_mul_cancel₀ (pow_ne_zero k₂ (norm_pos_iff.mp hϖ0)), one_smul]
    exact hu₂
  -- Step 1: On `E_1` (D = 0), obtain a monic annihilator `p_j` for each `T_j`
  let E1 := Mbar ⧸ J_M 1
  let mkE1 : Mbar →ₐ[K] E1 := Ideal.Quotient.mkₐ K (J_M 1)
  obtain ⟨cInv1, hcInv1⟩ := hc_inv 1
  have hE1 := quotient_basis_of_free_locus ϖ hϖ0 hϖ1 s₀ φbar B (fun i => toMbar (gen i))
    cA hB_ind hcA_span 0 cInv1 hcInv1
  let bas1 : Module.Basis (degLe r 0 × B) K E1 := Module.Basis.mk hE1.1 (by rw [hE1.2])
  have hp_ex : ∀ j : Fin d, ∃ p : Polynomial K,
      p.Monic ∧ Polynomial.aeval (mkE1 (toMbar (π (tateX (Fin.castAdd (d + 1) j))))) p = 0 :=
    fun j => exists_monic_annihilator_of_basis bas1
      (mkE1 (toMbar (π (tateX (Fin.castAdd (d + 1) j)))))
  choose pT hpT_monic hpT_ev using hp_ex
  let L₀ : ℕ := 1 + Finset.univ.sup fun j : Fin d => (pT j).natDegree
  -- Step 2: For every D : ℕ, compare K-dimension of E_{D+1} against ((D + 1) * L₀)^d
  have hdim_le : ∀ D : ℕ, (D + r).choose r ≤ 1 * ((D + 1) * L₀ + 1) ^ d := by
    intro D
    let E := Mbar ⧸ J_M (D + 1)
    let mkE : Mbar →ₐ[K] E := Ideal.Quotient.mkₐ K (J_M (D + 1))
    let bE : degLe r D × B → E := fun p =>
      mkE (φbar (β_U (tateMonomial p.1.1)) * toMbar (gen p.2.1))
    obtain ⟨cInv, hcInv⟩ := hc_inv (D + 1)
    obtain ⟨dInv, hdInv⟩ := hd_inv (D + 1)
    have hE := quotient_basis_of_free_locus ϖ hϖ0 hϖ1 s₀ φbar B (fun i => toMbar (gen i))
      cA hB_ind hcA_span D cInv hcInv
    let basE : Module.Basis (degLe r D × B) K E := Module.Basis.mk hE.1 (by rw [hE.2])
    let Φ : E ≃ₗ[K] (degLe r D × B → K) := basE.equivFun
    have hJM_pow : (J_M 1) ^ (D + 1) ≤ J_M (D + 1) := by
      dsimp only [J_M, I_pow]; rw [← Ideal.map_pow, ← Ideal.map_pow, pow_one]
    have hpT_pow_ev : ∀ j : Fin d,
        Polynomial.aeval (mkE (toMbar (π (tateX (Fin.castAdd (d + 1) j)))))
          (pT j ^ (D + 1)) = 0 := by
      intro j
      have hmem1 : Polynomial.aeval (toMbar (π (tateX (Fin.castAdd (d + 1) j)))) (pT j) ∈
          J_M 1 := by
        rw [← Ideal.Quotient.eq_zero_iff_mem]
        change mkE1 (Polynomial.aeval (toMbar (π (tateX (Fin.castAdd (d + 1) j)))) (pT j)) = 0
        rw [← Polynomial.aeval_algHom_apply mkE1]; exact hpT_ev j
      have hmemN := hJM_pow (Ideal.pow_mem_pow hmem1 (D + 1))
      rw [map_pow, Polynomial.aeval_algHom_apply mkE, ← map_pow]
      exact Ideal.Quotient.eq_zero_iff_mem.mpr hmemN
    have hF0_unit : IsUnit (mkE f0) := by
      have hmul : mkE f0 * mkE (wA * φbar (cInv * dInv)) = 1 := by
        rw [← map_mul, ← mul_assoc, hfw, ← map_mul, ← sub_eq_zero, ← map_one mkE, ← map_sub,
          ← map_one φbar, ← map_sub]
        refine Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_map_of_mem φbar.toRingHom ?_)
        have hsplit : cA * dA * (cInv * dInv) - 1 =
            (cA * cInv - 1) * (dA * dInv) + (dA * dInv - 1) := by ring
        rw [hsplit]
        exact Ideal.add_mem _ (Ideal.mul_mem_right _ _ hcInv) hdInv
      exact ⟨⟨mkE f0, mkE (wA * φbar (cInv * dInv)), hmul, by rw [mul_comm]; exact hmul⟩, rfl⟩
    let C_E : ℝ := ∑ i : Fin q, ∑ α : degLe r D,
      ‖Φ (mkE (φbar (β_U (tateMonomial α.1)) * toMbar (gen i)))‖
    have hCE_nonneg : 0 ≤ C_E :=
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _
    have hbound_R : ∀ x : R, ‖Φ (mkE (toMbar x))‖ ≤ C_E := by
      intro x
      obtain ⟨cs, hcs⟩ := hgen x
      have hx_eq : mkE (toMbar x) = ∑ i : Fin q, ∑ α : degLe r D,
          (shiftEquiv s₀ (cs i)).coeff α.1 •
            mkE (φbar (β_U (tateMonomial α.1)) * toMbar (gen i)) := by
        have h1 : toMbar x =
            ∑ i : Fin q, φbar (toLocK ϖ hϖ0 hϖ1 _ (cs i)) * toMbar (gen i) := by
          rw [hcs, map_sum]
          refine Finset.sum_congr rfl fun i _ => by
            change qM (toLocK ϖ hϖ0 hϖ1 R (φ (cs i) * gen i)) =
              qM (φ_K (toLocK ϖ hϖ0 hϖ1 (TateAlgebraO K r) (cs i))) *
                qM (toLocK ϖ hϖ0 hϖ1 R (gen i))
            rw [map_mul, map_mul, locKMap_toLocK]
        rw [h1, map_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        let fU := shiftEquiv s₀ (cs i)
        rw [tate_shift_beta_inv ϖ hϖ0 hϖ1 s₀ (cs i)]
        have hz0 : mkE (φbar (β_U (fU - ∑ α ∈ degLe r D,
            (⟨fU.coeff α, fU.norm_le_one α⟩ : unitDiskSubring K) • tateMonomial α)) *
            toMbar (gen i)) = 0 :=
          Ideal.Quotient.eq_zero_iff_mem.mpr
            (Ideal.mul_mem_right _ _ (Ideal.mem_map_of_mem φbar.toRingHom
              (Ideal.mem_map_of_mem β_U (tate_trunc_mod_pow D fU))))
        rw [map_sub, map_sub, sub_mul, map_sub, sub_eq_zero] at hz0
        rw [hz0, map_sum, map_sum, Finset.sum_mul, map_sum, ← Finset.sum_coe_sort (degLe r D)]
        refine Finset.sum_congr rfl fun α _ => by
          rw [tate_shift_beta_smul, map_smul, Algebra.smul_mul_assoc, map_smul]
      rw [hx_eq, map_sum]
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
      rw [map_sum]
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun α _ => ?_)
      rw [map_smul, norm_smul]
      exact mul_le_of_le_one_left (norm_nonneg _) ((shiftEquiv s₀ (cs i)).norm_le_one α.1)
    let evT : MvPolynomial (Fin d) K →ₐ[K] E :=
      MvPolynomial.aeval fun j => mkE (toMbar (π (tateX (Fin.castAdd (d + 1) j))))
    let W_E : Subalgebra K E := evT.range
    have hW_closed : IsClosed (W_E.toSubmodule.map Φ.toLinearMap : Set (degLe r D × B → K)) := by
      have _ : Module.Finite K (W_E.toSubmodule.map Φ.toLinearMap) :=
        Module.Finite.of_injective (W_E.toSubmodule.map Φ.toLinearMap).subtype Subtype.val_injective
      exact (W_E.toSubmodule.map Φ.toLinearMap).closed_of_finiteDimensional
    have hlimit_in_W : ∀ {m : ℕ} (ψ : TateAlgebraO K m →ₐ[unitDiskSubring K] R)
        (g : TateAlgebraO K m),
        (∀ M : ℕ, mkE (toMbar (ψ (polyToTate (truncBox M g)))) ∈ W_E) →
        mkE (toMbar (ψ g)) ∈ W_E := by
      intro m ψ g htrunc_W
      have hMk : ∀ k : ℕ, ∃ M : ℕ, ∀ I : Fin m →₀ ℕ,
          ‖(g - polyToTate (truncBox M g)).coeff I‖ ≤ ‖(ϖ : K)‖ ^ k := fun k => by
        obtain ⟨M₀, hM₀⟩ := exists_truncBox_norm_le g (pow_pos hϖ0 k)
        exact ⟨M₀, hM₀ M₀ le_rfl⟩
      choose Mk hMk using hMk
      have hseq_mem : ∀ k : ℕ,
          Φ (mkE (toMbar (ψ (polyToTate (truncBox (Mk k) g))))) ∈
            (W_E.toSubmodule.map Φ.toLinearMap : Set (degLe r D × B → K)) := fun k =>
        ⟨mkE (toMbar (ψ (polyToTate (truncBox (Mk k) g)))), htrunc_W (Mk k), rfl⟩
      have hseq_tend : Tendsto (fun k : ℕ =>
          Φ (mkE (toMbar (ψ (polyToTate (truncBox (Mk k) g)))))) atTop
          (nhds (Φ (mkE (toMbar (ψ g))))) := by
        rw [Metric.tendsto_nhds]
        intro ε hε
        have hlimC : Tendsto (fun k : ℕ => ‖(ϖ : K)‖ ^ k * C_E) atTop (nhds 0) := by
          simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hϖ0.le hϖ1).mul_const C_E
        have hev := (Metric.tendsto_nhds.mp hlimC) ε hε
        rw [Filter.eventually_atTop] at hev ⊢
        obtain ⟨K₀, hK₀⟩ := hev
        refine ⟨K₀, fun k hk => ?_⟩
        let diff := g - polyToTate (truncBox (Mk k) g)
        have hϖk_ne : (ϖ : K) ^ k ≠ 0 := pow_ne_zero k (norm_pos_iff.mp hϖ0)
        let scaled : TateAlgebraO K m :=
          { coeff := fun I => ((ϖ : K) ^ k)⁻¹ * diff.coeff I
            norm_le_one := fun I => by
              rw [norm_mul, norm_inv, norm_pow]
              exact (inv_mul_le_iff₀ (pow_pos hϖ0 k)).mpr (by simpa using hMk k I)
            tendsto_zero := by
              simpa [norm_mul, mul_zero] using diff.tendsto_zero.const_mul ‖((ϖ : K) ^ k)⁻¹‖ }
        have hdiff_eq : diff = (ϖ ^ k) • scaled := tate_ext fun I => by
          rw [Algebra.smul_def, tate_coeff_mul, Finset.sum_eq_single (0, I)]
          · change diff.coeff I =
                (if (0 : Fin m →₀ ℕ) = 0 then ((ϖ ^ k : unitDiskSubring K) : K) else 0) *
                (((ϖ : K) ^ k)⁻¹ * diff.coeff I)
            rw [if_pos rfl, SubmonoidClass.coe_pow, ← mul_assoc, mul_inv_cancel₀ hϖk_ne, one_mul]
          · intro p hp hne
            rw [mem_antidiag_iff] at hp
            by_cases h0 : p.1 = 0
            · exfalso; apply hne; exact Prod.ext h0 (by rw [h0, zero_add] at hp; exact hp)
            · change (if p.1 = 0 then _ else 0) * _ = 0; simp [h0]
          · intro hnot; exact absurd (mem_antidiag_iff.mpr (zero_add I)) hnot
        have hΦ_diff : Φ (mkE (toMbar (ψ g))) -
            Φ (mkE (toMbar (ψ (polyToTate (truncBox (Mk k) g))))) =
            ((ϖ : K) ^ k) • Φ (mkE (toMbar (ψ scaled))) := by
          rw [← map_sub, ← map_sub, ← map_sub, ← map_sub]
          change Φ (mkE (qM (toLocK ϖ hϖ0 hϖ1 R (ψ diff)))) = _
          rw [hdiff_eq, map_smul, Algebra.smul_def, map_mul, toLocK_algebraMap_O,
            SubmonoidClass.coe_pow, ← Algebra.smul_def, map_smul, map_smul, map_smul]
          rfl
        rw [dist_eq_norm, norm_sub_rev, hΦ_diff, norm_smul, norm_pow]
        have h1 : ‖(ϖ : K)‖ ^ k * ‖Φ (mkE (toMbar (ψ scaled)))‖ ≤ ‖(ϖ : K)‖ ^ k * C_E :=
          mul_le_mul_of_nonneg_left (hbound_R (ψ scaled)) (pow_nonneg hϖ0.le k)
        have h2 := hK₀ k hk
        rw [Real.dist_eq, sub_zero,
          abs_of_nonneg (mul_nonneg (pow_nonneg hϖ0.le k) hCE_nonneg)] at h2
        exact h1.trans_lt h2
      obtain ⟨y, hy, hy_eq⟩ :=
        hW_closed.mem_of_tendsto hseq_tend (Filter.Eventually.of_forall hseq_mem)
      rwa [← Φ.injective hy_eq]
    have hembedLeft_in_W : ∀ g : TateAlgebraO K d, mkE (toMbar (π (embedLeft g))) ∈ W_E := by
      intro g
      refine hlimit_in_W (π.comp embedLeft) g fun M => ?_
      change mkE (toMbar (π (embedLeft (polyToTate (truncBox M g))))) ∈ W_E
      have hmap : ∀ p : MvPolynomial (Fin d) (unitDiskSubring K),
          mkE (toMbar (π (embedLeft (polyToTate p)))) =
            evT (MvPolynomial.map (unitDiskSubring K).subtype p) := by
        intro p
        refine MvPolynomial.induction_on (motive := fun p =>
            mkE (toMbar (π (embedLeft (polyToTate p)))) =
              evT (MvPolynomial.map (unitDiskSubring K).subtype p))
          p (fun c => ?_) (fun a b ha hb => ?_) (fun a i ha => ?_)
        · rw [MvPolynomial.map_C, MvPolynomial.C_eq_algebraMap, polyToTate.commutes,
            embedLeft.commutes, π.commutes]
          change mkE (qM (toLocK ϖ hϖ0 hϖ1 R (algebraMap (unitDiskSubring K) R c))) =
            evT (MvPolynomial.C (c : K))
          rw [toLocK_algebraMap_O, qM.commutes, mkE.commutes, MvPolynomial.aeval_C]
        · rw [map_add, map_add, map_add, map_add, map_add, map_add, map_add, ha, hb]
        · rw [map_mul, map_mul, map_mul, map_mul, map_mul, map_mul, map_mul, ha,
            polyToTate_X, embedLeft_tateX, MvPolynomial.map_X]
          simp [evT]
      rw [hmap (truncBox M g)]
      exact ⟨MvPolynomial.map (unitDiskSubring K).subtype (truncBox M g), rfl⟩
    have hF0_in_W : mkE f0 ∈ W_E := hembedLeft_in_W (F 0)
    have hF0_inv_in_W : ∃ u : E, u ∈ W_E ∧ mkE f0 * u = 1 := by
      obtain ⟨p, hpm, hpa⟩ := exists_monic_annihilator_of_basis basE (mkE f0)
      obtain ⟨q_inv, hq_inv⟩ := exists_poly_inv_of_aeval_zero hF0_unit p hpm.ne_zero hpa
      refine ⟨Polynomial.aeval (mkE f0) q_inv, ?_, hq_inv⟩
      rw [Polynomial.aeval_eq_sum_range]
      exact Subalgebra.sum_mem W_E fun k _ =>
        Subalgebra.smul_mem W_E (Subalgebra.pow_mem W_E hF0_in_W k) _
    obtain ⟨uF0, huF0_W, huF0_eq⟩ := hF0_inv_in_W
    have hY_in_W : ∀ j : Fin (d + 1),
        mkE (toMbar (π (tateX (Fin.natAdd d j)))) ∈ W_E := by
      intro j
      have hg := congr_arg (fun a => mkE (toMbar a)) (hgraph j)
      rw [map_mul, map_mul] at hg
      have hY_eq : mkE (toMbar (π (tateX (Fin.natAdd d j)))) =
          uF0 * mkE (toMbar (π (embedLeft (F j.succ)))) := by
        calc mkE (toMbar (π (tateX (Fin.natAdd d j))))
            = 1 * mkE (toMbar (π (tateX (Fin.natAdd d j)))) := (one_mul _).symm
          _ = (mkE f0 * uF0) * mkE (toMbar (π (tateX (Fin.natAdd d j)))) := by rw [huF0_eq]
          _ = uF0 * (mkE f0 * mkE (toMbar (π (tateX (Fin.natAdd d j))))) := by ring
          _ = uF0 * mkE (toMbar (π (embedLeft (F j.succ)))) := by rw [hg]
      rw [hY_eq]
      exact Subalgebra.mul_mem W_E huF0_W (hembedLeft_in_W (F j.succ))
    have hC_in_W : ∀ g : TateAlgebraO K (d + (d + 1)), mkE (toMbar (π g)) ∈ W_E := by
      intro g
      refine hlimit_in_W π g fun M => ?_
      have hpoly_W : ∀ p : MvPolynomial (Fin (d + (d + 1))) (unitDiskSubring K),
          mkE (toMbar (π (polyToTate p))) ∈ W_E := by
        intro p
        refine MvPolynomial.induction_on (motive := fun p => mkE (toMbar (π (polyToTate p))) ∈ W_E)
          p (fun c => ?_) (fun a b ha hb => ?_) (fun a k ha => ?_)
        · rw [MvPolynomial.C_eq_algebraMap, polyToTate.commutes, π.commutes]
          change mkE (qM (toLocK ϖ hϖ0 hϖ1 R (algebraMap (unitDiskSubring K) R c))) ∈ W_E
          rw [toLocK_algebraMap_O, qM.commutes, mkE.commutes]
          exact W_E.algebraMap_mem (c : K)
        · rw [map_add, map_add, map_add, map_add]
          exact Subalgebra.add_mem W_E ha hb
        · rw [map_mul, map_mul, map_mul, map_mul, polyToTate_X]
          refine Subalgebra.mul_mem W_E ha ?_
          refine Fin.addCases (fun i => ?_) (fun j => hY_in_W j) k
          exact ⟨MvPolynomial.X i, by simp [evT]⟩
      exact hpoly_W (truncBox M g)
    have hW_top : ∀ z : E, z ∈ W_E := by
      intro z
      obtain ⟨m, rfl⟩ := Ideal.Quotient.mk_surjective z
      obtain ⟨z_raw, rfl⟩ := Ideal.Quotient.mk_surjective m
      obtain ⟨r_el, k, rfl⟩ := locK_surj ϖ hϖ0 hϖ1 R z_raw
      obtain ⟨g, rfl⟩ := hπ_surj r_el
      change mkE (qM (((ϖ : K) ^ k)⁻¹ • toLocK ϖ hϖ0 hϖ1 R (π g))) ∈ W_E
      rw [map_smul, map_smul]
      exact Subalgebra.smul_mem W_E (hC_in_W g) _
    let L : ℕ := L₀ * (D + 1)
    let spanVec : (Fin d → Fin L) → E := fun e =>
      ∏ j : Fin d, mkE (toMbar (π (tateX (Fin.castAdd (d + 1) j)))) ^ (e j).val
    have hspan_all : ∀ z : E, z ∈ Submodule.span K (Set.range spanVec) := by
      intro z
      obtain ⟨P, hP⟩ := hW_top z
      rw [← hP, P.as_sum, map_sum]
      refine Submodule.sum_mem _ fun I _ => ?_
      have hm : evT (MvPolynomial.monomial I (MvPolynomial.coeff I P)) =
          MvPolynomial.coeff I P •
            ∏ j : Fin d, mkE (toMbar (π (tateX (Fin.castAdd (d + 1) j)))) ^ (I j) := by
        rw [MvPolynomial.monomial_eq, map_mul, MvPolynomial.aeval_C,
          Finsupp.prod_fintype _ _ (fun _ => pow_zero _), map_prod, ← Algebra.smul_def]
        congr 1
        refine Finset.prod_congr rfl fun j _ => by simp [evT]
      change evT (MvPolynomial.monomial I (MvPolynomial.coeff I P)) ∈ _
      rw [hm]
      refine Submodule.smul_mem _ _ (prod_pow_mem_span_box _ (fun j k => ?_) I)
      have hdeg_le : (pT j ^ (D + 1)).natDegree ≤ L := by
        rw [(hpT_monic j).natDegree_pow]
        have hj_le : (pT j).natDegree ≤ L₀ := by
          have := Finset.le_sup (f := fun j : Fin d => (pT j).natDegree) (Finset.mem_univ j)
          omega
        dsimp only [L]; rw [mul_comm L₀ (D + 1)]
        exact Nat.mul_le_mul_left (D + 1) hj_le
      refine Submodule.span_mono ?_
        (pow_mem_span_of_monic_aeval_zero ((hpT_monic j).pow (D + 1)) (hpT_pow_ev j) k)
      rintro _ ⟨i, rfl⟩
      exact ⟨⟨i.1, lt_of_lt_of_le i.2 hdeg_le⟩, rfl⟩
    have hcard_le := card_le_of_linearIndependent_in_span hE.1 (fun a => hspan_all (bE a))
    rw [Fintype.card_prod, Fintype.card_coe, Fintype.card_coe, card_degLe,
      Fintype.card_fun, Fintype.card_fin, Fintype.card_fin] at hcard_le
    have hB_pos : 1 ≤ B.card := Finset.card_pos.mpr hB_ne
    have h1 : (D + r).choose r ≤ (D + r).choose r * B.card :=
      Nat.le_mul_of_pos_right _ (by omega)
    have h2 : L ^ d ≤ 1 * ((D + 1) * L₀ + 1) ^ d := by
      rw [one_mul]; dsimp only [L]; rw [mul_comm L₀ (D + 1)]
      exact Nat.pow_le_pow_left (by omega) d
    exact h1.trans (hcard_le.trans h2)
  exact le_of_choose_le_poly hdim_le

/-- Wrapper giving a clean `Algebra (ResidueField K)` instance on
`R ⧸ Ideal.map _ (openDiskIdeal K)`. -/
private def ModOpenDisk (K : Type u) [NormedField K] [IsUltrametricDist K]
    (R : Type u) [CommRing R] [Algebra (unitDiskSubring K) R] : Type u :=
  R ⧸ Ideal.map (algebraMap (unitDiskSubring K) R) (openDiskIdeal K)

private noncomputable instance modOpenDiskCommRing (K : Type u) [NormedField K]
    [IsUltrametricDist K] (R : Type u) [CommRing R] [Algebra (unitDiskSubring K) R] :
    CommRing (ModOpenDisk K R) :=
  inferInstanceAs (CommRing (R ⧸ Ideal.map (algebraMap (unitDiskSubring K) R) (openDiskIdeal K)))

private noncomputable instance modOpenDiskAlgebra (K : Type u) [NormedField K]
    [IsUltrametricDist K] (R : Type u) [CommRing R] [Algebra (unitDiskSubring K) R] :
    Algebra (ResidueField K) (ModOpenDisk K R) :=
  (Ideal.Quotient.lift (openDiskIdeal K)
    ((Ideal.Quotient.mk (Ideal.map (algebraMap (unitDiskSubring K) R) (openDiskIdeal K))).comp
      (algebraMap (unitDiskSubring K) R))
    (fun _ ha => Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_map_of_mem _ ha))).toAlgebra

private theorem tateEval_sub {K : Type u} [NormedField K] [IsUltrametricDist K]
    [CompleteSpace K] {d : ℕ} (f g : TateAlgebraO K d) (x : Fin d → unitDiskSubring K) :
    tateEval (f - g) (fun i => (x i : K)) =
      tateEval f (fun i => (x i : K)) - tateEval g (fun i => (x i : K)) := by
  have := congr_arg Subtype.val (map_sub (tateEvalAlgHom x) f g)
  simpa [tateEvalAlgHom] using this

/-- Reduction of a Tate algebra homomorphism mod `openDiskIdeal K` commutes with `tateRed`. -/
private theorem modOpenDisk_aeval_tateRed {K : Type u} [NontriviallyNormedField K]
    [IsUltrametricDist K] [CompleteSpace K] {r : ℕ}
    {R : Type u} [CommRing R] [Algebra (unitDiskSubring K) R]
    (φ : TateAlgebraO K r →ₐ[unitDiskSubring K] R)
    (f : TateAlgebraO K r) :
    let Im : Ideal R := Ideal.map (algebraMap (unitDiskSubring K) R) (openDiskIdeal K)
    let mkIm : R →+* ModOpenDisk K R := Ideal.Quotient.mk Im
    let φbar : MvPolynomial (Fin r) (ResidueField K) →ₐ[ResidueField K] ModOpenDisk K R :=
      MvPolynomial.aeval fun i => mkIm (φ (tateX i))
    φbar (tateRed f) = mkIm (φ f) := by
  classical
  intro Im mkIm φbar
  let k := ResidueField K
  have hk_lift : ∀ a ∈ openDiskIdeal K, mkIm (algebraMap (unitDiskSubring K) R a) = 0 :=
    fun a ha => Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_map_of_mem _ ha)
  have hmkIm_alg : ∀ c : unitDiskSubring K,
      mkIm (algebraMap (unitDiskSubring K) R c) =
        algebraMap k (ModOpenDisk K R) (residueMk K c) := fun _ =>
    (Ideal.Quotient.lift_mk (openDiskIdeal K)
      (mkIm.comp (algebraMap (unitDiskSubring K) R)) hk_lift).symm
  have hfin : {I : Fin r →₀ ℕ | ¬ ‖f.coeff I‖ < (1 : ℝ)}.Finite := by
    have := f.tendsto_zero.eventually (Iio_mem_nhds zero_lt_one)
    rw [Filter.eventually_cofinite] at this
    simpa [Real.dist_eq, abs_of_nonneg (norm_nonneg _)] using this
  let S := hfin.toFinset
  let f_poly : TateAlgebraO K r :=
    ∑ I ∈ S, (⟨f.coeff I, f.norm_le_one I⟩ : unitDiskSubring K) • tateMonomial I
  let f_small : TateAlgebraO K r := f - f_poly
  have hf_small_lt : ∀ I : Fin r →₀ ℕ, ‖f_small.coeff I‖ < 1 := by
    intro I
    rw [tate_coeff_sub]
    dsimp only [f_poly]
    rw [tate_coeff_sum]
    have hsum : ∑ J ∈ S,
        ((⟨f.coeff J, f.norm_le_one J⟩ : unitDiskSubring K) • tateMonomial J).coeff I =
        ∑ J ∈ S, f.coeff J * (if I = J then (1 : K) else 0) :=
      Finset.sum_congr rfl fun J _ => by rw [tate_coeff_smul, coeff_tateMonomial]
    rw [hsum]
    by_cases hI : I ∈ S
    · rw [Finset.sum_eq_single I]
      · simp
      · intro J _ hne; rw [if_neg (Ne.symm hne), mul_zero]
      · intro hnot; exact absurd hI hnot
    · have h0 : ∑ J ∈ S, f.coeff J * (if I = J then (1 : K) else 0) = 0 :=
        Finset.sum_eq_zero fun J hJ => by
          rw [if_neg (fun (heq : I = J) => hI (heq ▸ hJ)), mul_zero]
      rw [h0, sub_zero]
      simpa [S] using hI
  have hsmall_red : tateRed f_small = 0 := by
    apply MvPolynomial.ext; intro I
    rw [coeff_tateRed, MvPolynomial.coeff_zero, residueMk_eq_zero_iff]
    exact hf_small_lt I
  have hsmall_mk : mkIm (φ f_small) = 0 := by
    by_cases hs0 : f_small = 0
    · rw [hs0, map_zero, map_zero]
    · obtain ⟨I₀, hI₀_ne, hI₀_max⟩ := exists_max_coeff hs0
      have hI₀_pos : 0 < ‖f_small.coeff I₀‖ := norm_pos_iff.mpr hI₀_ne
      let c_m : unitDiskSubring K := ⟨f_small.coeff I₀, f_small.norm_le_one I₀⟩
      have hc_mem : c_m ∈ openDiskIdeal K := hf_small_lt I₀
      let h_sc : TateAlgebraO K r :=
        { coeff := fun I => (f_small.coeff I₀)⁻¹ * f_small.coeff I
          norm_le_one := fun I => by
            rw [norm_mul, norm_inv]
            exact (inv_mul_le_iff₀ hI₀_pos).mpr (by simpa using hI₀_max I)
          tendsto_zero := by
            simpa [norm_mul, mul_zero] using
              f_small.tendsto_zero.const_mul ‖(f_small.coeff I₀)⁻¹‖ }
      have hfs_eq : f_small = algebraMap (unitDiskSubring K) _ c_m * h_sc := tate_ext fun I => by
        rw [tate_coeff_mul, Finset.sum_eq_single (0, I)]
        · change f_small.coeff I =
              (if (0 : Fin r →₀ ℕ) = 0 then f_small.coeff I₀ else 0) *
              ((f_small.coeff I₀)⁻¹ * f_small.coeff I)
          rw [if_pos rfl, ← mul_assoc, mul_inv_cancel₀ hI₀_ne, one_mul]
        · intro p hp hne
          rw [mem_antidiag_iff] at hp
          by_cases h0 : p.1 = 0
          · exfalso; apply hne; exact Prod.ext h0 (by rw [h0, zero_add] at hp; exact hp)
          · change (if p.1 = 0 then f_small.coeff I₀ else 0) * _ = 0; simp [h0]
        · intro hnot; exact absurd (mem_antidiag_iff.mpr (zero_add I)) hnot
      rw [hfs_eq, map_mul, φ.commutes, map_mul, hk_lift c_m hc_mem, zero_mul]
  have hf_eq : f = f_poly + f_small := by simp [f_small]
  rw [hf_eq, map_add, hsmall_red, add_zero, map_add, map_add, hsmall_mk, add_zero]
  dsimp only [f_poly]
  rw [map_sum, map_sum, map_sum, map_sum]
  refine Finset.sum_congr rfl fun I _ => ?_
  rw [Algebra.smul_def, map_mul, map_mul, map_mul, map_mul, φ.commutes, hmkIm_alg,
    tateMonomial_eq_prod, map_prod, map_prod, map_prod, map_prod]
  have hc_red : tateRed (algebraMap (unitDiskSubring K) (TateAlgebraO K r)
      ⟨f.coeff I, f.norm_le_one I⟩) =
      MvPolynomial.C (residueMk K ⟨f.coeff I, f.norm_le_one I⟩) := by
    apply MvPolynomial.ext; intro J
    rw [coeff_tateRed, MvPolynomial.coeff_C]
    by_cases hJ : J = 0
    · subst hJ
      have h1 : (⟨(algebraMap (unitDiskSubring K) (TateAlgebraO K r)
          ⟨f.coeff I, f.norm_le_one I⟩).coeff 0,
          (algebraMap (unitDiskSubring K) (TateAlgebraO K r)
            ⟨f.coeff I, f.norm_le_one I⟩).norm_le_one 0⟩ : unitDiskSubring K) =
          ⟨f.coeff I, f.norm_le_one I⟩ := Subtype.ext (by
        change (if (0 : Fin r →₀ ℕ) = 0 then f.coeff I else 0) = f.coeff I; simp)
      simp [h1]
    · rw [if_neg (Ne.symm hJ)]
      have h0 : (⟨(algebraMap (unitDiskSubring K) (TateAlgebraO K r)
          ⟨f.coeff I, f.norm_le_one I⟩).coeff J,
          (algebraMap (unitDiskSubring K) (TateAlgebraO K r)
            ⟨f.coeff I, f.norm_le_one I⟩).norm_le_one J⟩ : unitDiskSubring K) = 0 := Subtype.ext (by
        change (if J = 0 then f.coeff I else 0) = 0; simp [hJ])
      rw [h0, map_zero]
  rw [hc_red, MvPolynomial.aeval_C]
  congr 1
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [map_pow, map_pow, map_pow, map_pow]
  congr 1
  have hX_red : tateRed (tateX (K := K) i) = MvPolynomial.X i := by
    apply MvPolynomial.ext; intro J
    rw [coeff_tateRed, MvPolynomial.coeff_X]
    by_cases hJ : J = Finsupp.single i 1
    · subst hJ
      have h1 : (⟨(tateX (K := K) i).coeff (Finsupp.single i 1),
          (tateX (K := K) i).norm_le_one (Finsupp.single i 1)⟩ : unitDiskSubring K) = 1 :=
        Subtype.ext (by
          change (if Finsupp.single i 1 = Finsupp.single i 1 then (1 : K) else 0) = 1; simp)
      rw [h1, map_one, if_pos rfl]
    · rw [if_neg (Ne.symm hJ)]
      have h0 : (⟨(tateX (K := K) i).coeff J,
          (tateX (K := K) i).norm_le_one J⟩ : unitDiskSubring K) = 0 :=
        Subtype.ext (by change (if J = Finsupp.single i 1 then (1 : K) else 0) = 0; simp [hJ])
      rw [h0, map_zero]
  rw [hX_red, MvPolynomial.aeval_X]

/-- A finitely generated `k[T_1,...,T_r]`-module algebra cannot contain an injective image of
`k[Y_0,...,Y_d]` when `r ≤ d`. -/
private theorem poly_alg_map_not_injective {k : Type u} [Field k] {d r q : ℕ}
    {Rbar : Type u} [CommRing Rbar] [Algebra k Rbar]
    (hr_le : r ≤ d)
    (φbar : MvPolynomial (Fin r) k →ₐ[k] Rbar)
    (genbar : Fin q → Rbar)
    (hgenbar : ∀ y : Rbar, ∃ cs : Fin q → MvPolynomial (Fin r) k,
      y = ∑ i : Fin q, φbar (cs i) * genbar i)
    (θ : MvPolynomial (Fin (d + 1)) k →ₐ[k] Rbar) :
    ¬ Function.Injective θ := by
  classical
  intro hθ_inj
  obtain ⟨c1, hc1⟩ := hgenbar 1
  have hA_ex : ∀ j : Fin (d + 1), ∃ A : Fin q → MvPolynomial (Fin r) k,
      θ (MvPolynomial.X j) = ∑ i : Fin q, φbar (A i) * genbar i := fun j => hgenbar _
  choose A hA using hA_ex
  have hB_ex : ∀ (i₁ i₂ : Fin q), ∃ B : Fin q → MvPolynomial (Fin r) k,
      genbar i₁ * genbar i₂ = ∑ i : Fin q, φbar (B i) * genbar i := fun i₁ i₂ => hgenbar _
  choose Bm hBm using hB_ex
  let pdeg (p : MvPolynomial (Fin r) k) : ℕ := p.support.sup totalDeg
  let M₀ : ℕ := 1 + (Finset.univ.sup fun i => pdeg (c1 i)) +
    (Finset.univ.sup fun p : Fin (d + 1) × Fin q => pdeg (A p.1 p.2)) +
    (Finset.univ.sup fun p : Fin q × Fin q × Fin q => pdeg (Bm p.1 p.2.1 p.2.2))
  let M : ℕ := 2 * M₀
  have hpoly_span : ∀ (L : ℕ) (p : MvPolynomial (Fin r) k) (i : Fin q),
      (∀ β ∈ p.support, totalDeg β ≤ L) →
      φbar p * genbar i ∈ Submodule.span k (Set.range
        (fun t : degLe r L × Fin q => φbar (MvPolynomial.monomial t.1.1 1) * genbar t.2)) := by
    intro L p i hpL
    rw [p.as_sum, map_sum, Finset.sum_mul]
    refine Submodule.sum_mem _ fun β hβ => ?_
    have hm : MvPolynomial.monomial β (MvPolynomial.coeff β p) =
        MvPolynomial.C (MvPolynomial.coeff β p) * MvPolynomial.monomial β 1 := by
      rw [MvPolynomial.C_mul_monomial, mul_one]
    rw [hm, map_mul, MvPolynomial.C_eq_algebraMap, AlgHom.commutes,
      ← Algebra.smul_def, Algebra.smul_mul_assoc]
    refine Submodule.smul_mem _ _ ?_
    exact Submodule.subset_span ⟨((⟨β, mem_degLe_iff.mpr (hpL β hβ)⟩ : degLe r L), i), rfl⟩
  have hmon_span : ∀ (D : ℕ) (α : Fin (d + 1) →₀ ℕ), totalDeg α ≤ D →
      θ (MvPolynomial.monomial α 1) ∈ Submodule.span k (Set.range
        (fun t : degLe r ((D + 1) * M) × Fin q =>
          φbar (MvPolynomial.monomial t.1.1 1) * genbar t.2)) := by
    intro D
    induction D with
    | zero =>
      intro α hα
      have hα0 : α = 0 := by
        ext j; have := apply_le_totalDeg α j
        simp only [Finsupp.coe_zero, Pi.zero_apply]; omega
      subst hα0
      rw [MvPolynomial.monomial_zero', MvPolynomial.C_1, map_one, hc1]
      refine Submodule.sum_mem _ fun i _ => hpoly_span ((0 + 1) * M) (c1 i) i fun β hβ => ?_
      have h1 : totalDeg β ≤ pdeg (c1 i) := Finset.le_sup (f := totalDeg) hβ
      have h2 : pdeg (c1 i) ≤ Finset.univ.sup (fun i => pdeg (c1 i)) :=
        Finset.le_sup (f := fun i => pdeg (c1 i)) (Finset.mem_univ i)
      omega
    | succ D ih =>
      intro α hα
      by_cases hlt : totalDeg α ≤ D
      · refine Submodule.span_mono ?_ (ih α hlt)
        rintro _ ⟨⟨⟨β, hβ⟩, i⟩, rfl⟩
        exact ⟨((⟨β, mem_degLe_iff.mpr (by have := mem_degLe_iff.mp hβ; nlinarith)⟩ :
          degLe r ((D + 1 + 1) * M)), i), rfl⟩
      · have hpos : 0 < totalDeg α := by omega
        have hex_j : ∃ j : Fin (d + 1), 0 < α j := by
          by_contra hall; push Not at hall
          have : totalDeg α = 0 :=
            Finset.sum_eq_zero fun j _ => Nat.eq_zero_of_le_zero (hall j)
          omega
        obtain ⟨j₀, hj₀⟩ := hex_j
        let α' : Fin (d + 1) →₀ ℕ := α - Finsupp.single j₀ 1
        have hα_eq : α = α' + Finsupp.single j₀ 1 := by
          ext j; dsimp only [α']
          simp only [Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_apply]
          split_ifs with h
          · subst h; omega
          · omega
        have hα'_td : totalDeg α' ≤ D := by
          have hsum : totalDeg α = totalDeg α' + 1 := by
            rw [hα_eq]; simp only [totalDeg, Finsupp.add_apply, Finset.sum_add_distrib]
            congr 1
            rw [Finset.sum_eq_single j₀]
            · simp
            · intro j _ hj; exact Finsupp.single_eq_of_ne hj
            · intro hnot; exact absurd (Finset.mem_univ j₀) hnot
          omega
        have hmon_split : MvPolynomial.monomial α (1 : k) =
            MvPolynomial.monomial α' 1 * MvPolynomial.X j₀ := by
          rw [hα_eq, MvPolynomial.X, MvPolynomial.monomial_mul, mul_one]
        rw [hmon_split, map_mul]
        refine Submodule.span_induction ?_ ?_ ?_ ?_ (ih α' hα'_td)
        · rintro _ ⟨⟨⟨β, hβ⟩, i₁⟩, rfl⟩
          rw [hA j₀, Finset.mul_sum]
          refine Submodule.sum_mem _ fun i₂ _ => ?_
          have hre : φbar (MvPolynomial.monomial β 1) * genbar i₁ *
              (φbar (A j₀ i₂) * genbar i₂) =
              φbar (MvPolynomial.monomial β 1 * A j₀ i₂) * (genbar i₁ * genbar i₂) := by
            rw [map_mul]; ring
          rw [hre, hBm i₁ i₂, Finset.mul_sum]
          refine Submodule.sum_mem _ fun i₃ _ => ?_
          have hre2 : φbar (MvPolynomial.monomial β 1 * A j₀ i₂) *
              (φbar (Bm i₁ i₂ i₃) * genbar i₃) =
              φbar (MvPolynomial.monomial β 1 * A j₀ i₂ * Bm i₁ i₂ i₃) * genbar i₃ := by
            simp only [map_mul]; ring
          rw [hre2]
          refine hpoly_span ((D + 1 + 1) * M) _ i₃ fun γ hγ => ?_
          have hβ_le : totalDeg β ≤ (D + 1) * M := mem_degLe_iff.mp hβ
          have hA_le : ∀ δ ∈ (A j₀ i₂).support, totalDeg δ ≤ M₀ := fun δ hδ => by
            have h1 : totalDeg δ ≤ pdeg (A j₀ i₂) := Finset.le_sup (f := totalDeg) hδ
            have h2 : pdeg (A j₀ i₂) ≤
                Finset.univ.sup (fun p : Fin (d + 1) × Fin q => pdeg (A p.1 p.2)) :=
              Finset.le_sup (f := fun p : Fin (d + 1) × Fin q => pdeg (A p.1 p.2))
                (Finset.mem_univ (j₀, i₂))
            omega
          have hB_le : ∀ δ ∈ (Bm i₁ i₂ i₃).support, totalDeg δ ≤ M₀ := fun δ hδ => by
            have h1 : totalDeg δ ≤ pdeg (Bm i₁ i₂ i₃) := Finset.le_sup (f := totalDeg) hδ
            have h2 : pdeg (Bm i₁ i₂ i₃) ≤
                Finset.univ.sup (fun p : Fin q × Fin q × Fin q => pdeg (Bm p.1 p.2.1 p.2.2)) :=
              Finset.le_sup (f := fun p : Fin q × Fin q × Fin q => pdeg (Bm p.1 p.2.1 p.2.2))
                (Finset.mem_univ (i₁, i₂, i₃))
            omega
          have hsupp_mul : ∀ {p₁ p₂ : MvPolynomial (Fin r) k} {L₁ L₂ : ℕ},
              (∀ δ ∈ p₁.support, totalDeg δ ≤ L₁) →
              (∀ δ ∈ p₂.support, totalDeg δ ≤ L₂) →
              ∀ δ ∈ (p₁ * p₂).support, totalDeg δ ≤ L₁ + L₂ := by
            intro p₁ p₂ L₁ L₂ h1 h2 δ hδ
            have hne : MvPolynomial.coeff δ (p₁ * p₂) ≠ 0 := MvPolynomial.mem_support_iff.mp hδ
            rw [MvPolynomial.coeff_mul] at hne
            obtain ⟨q_pair, hq_mem, hq_ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
            rw [mem_antidiag_iff] at hq_mem
            have hq1 := h1 q_pair.1 (MvPolynomial.mem_support_iff.mpr (left_ne_zero_of_mul hq_ne))
            have hq2 := h2 q_pair.2 (MvPolynomial.mem_support_iff.mpr (right_ne_zero_of_mul hq_ne))
            have htd : totalDeg q_pair.1 + totalDeg q_pair.2 = totalDeg δ := by
              rw [← hq_mem]; simp only [totalDeg, Finsupp.add_apply, Finset.sum_add_distrib]
            omega
          have hmon_supp : ∀ δ ∈ (MvPolynomial.monomial β (1 : k)).support,
              totalDeg δ ≤ (D + 1) * M := fun δ hδ => by
            have h1 : δ = β := by
              have hne := MvPolynomial.mem_support_iff.mp hδ
              rw [MvPolynomial.coeff_monomial] at hne
              by_contra h; exact hne (if_neg (Ne.symm h))
            rw [h1]; exact hβ_le
          have hγ_le := hsupp_mul (hsupp_mul hmon_supp hA_le) hB_le γ hγ
          have hM_eq : (D + 1) * M + M₀ + M₀ = (D + 1 + 1) * M := by dsimp only [M]; ring
          omega
        · rw [zero_mul]; exact Submodule.zero_mem _
        · intro a b _ _ ha hb; rw [add_mul a b]; exact Submodule.add_mem _ ha hb
        · intro c a _ ha; rw [Algebra.smul_mul_assoc]; exact Submodule.smul_mem _ c ha
  have hchoose_bound : ∀ D : ℕ, (D + (d + 1)).choose (d + 1) ≤ q * ((D + 1) * M + 1) ^ d := by
    intro D
    have hind : LinearIndependent k (fun α : degLe (d + 1) D =>
        θ (MvPolynomial.monomial α.1 1)) := by
      rw [Fintype.linearIndependent_iff]
      intro c hc
      have hsum0 : θ (∑ α : degLe (d + 1) D, c α • MvPolynomial.monomial α.1 1) = 0 := by
        rw [map_sum]; simpa only [map_smul] using hc
      have hp0 : ∑ α : degLe (d + 1) D, c α • MvPolynomial.monomial α.1 (1 : k) = 0 :=
        hθ_inj (by rw [hsum0, map_zero])
      intro α₀
      have hc0 := congr_arg (MvPolynomial.coeff α₀.1) hp0
      rw [MvPolynomial.coeff_zero, MvPolynomial.coeff_sum, Finset.sum_eq_single α₀] at hc0
      · simpa [MvPolynomial.coeff_smul, MvPolynomial.coeff_monomial] using hc0
      · intro α _ hne
        have hne' : α.1 ≠ α₀.1 := fun heq => hne (Subtype.ext heq)
        simp [MvPolynomial.coeff_smul, MvPolynomial.coeff_monomial, hne']
      · intro hnot; exact absurd (Finset.mem_univ α₀) hnot
    have hle := card_le_of_linearIndependent_in_span hind
      (fun α => hmon_span D α.1 (mem_degLe_iff.mp α.2))
    rw [Fintype.card_coe, card_degLe, Fintype.card_prod, Fintype.card_coe, Fintype.card_fin] at hle
    have hbox : (degLe r ((D + 1) * M)).card ≤ ((D + 1) * M + 1) ^ r := by
      rw [← card_boxDeg]
      exact Finset.card_le_card (Finset.filter_subset _ _)
    have hpow : ((D + 1) * M + 1) ^ r ≤ ((D + 1) * M + 1) ^ d :=
      Nat.pow_le_pow_right (by omega) hr_le
    calc (D + (d + 1)).choose (d + 1)
        ≤ (degLe r ((D + 1) * M)).card * q := hle
      _ = q * (degLe r ((D + 1) * M)).card := mul_comm _ _
      _ ≤ q * ((D + 1) * M + 1) ^ d := Nat.mul_le_mul_left q (hbox.trans hpow)
  have hcontra := le_of_choose_le_poly hchoose_bound
  omega

/-- Single Polynomial Lemma: for any `F_0, F_1, ..., F_{d+1} ∈ O⟨T_1,...,T_d⟩`, there exists a
nonzero polynomial `P ∈ k[Y_0,...,Y_d]` vanishing on `(red(F_{j+1}(x) / F_0(x)))` whenever
`0 < ‖F_0(x)‖` and `‖F_{j+1}(x)‖ ≤ ‖F_0(x)‖`. -/
private theorem single_poly_lemma {K : Type u} [NontriviallyNormedField K]
    [IsUltrametricDist K] [CompleteSpace K] {d : ℕ} (F : Fin (d + 2) → TateAlgebraO K d) :
    ∃ P : MvPolynomial (Fin (d + 1)) (ResidueField K), P ≠ 0 ∧
      ∀ (x : Fin d → unitDiskSubring K)
        (h0 : 0 < ‖tateEval (F 0) (fun i => (x i : K))‖)
        (hle : ∀ j : Fin (d + 1),
          ‖tateEval (F j.succ) (fun i => (x i : K))‖ ≤
            ‖tateEval (F 0) (fun i => (x i : K))‖),
        MvPolynomial.eval
          (fun j : Fin (d + 1) =>
            residueMk K ⟨tateEval (F j.succ) (fun i => (x i : K)) /
              tateEval (F 0) (fun i => (x i : K)), by
                show ‖tateEval (F j.succ) _ / tateEval (F 0) _‖ ≤ 1
                rw [norm_div]
                exact (div_le_one h0).mpr (hle j)⟩) P = 0 := by
  classical
  let ValidX (x : Fin d → unitDiskSubring K) : Prop :=
    0 < ‖tateEval (F 0) (fun i => (x i : K))‖ ∧
    ∀ j : Fin (d + 1),
      ‖tateEval (F j.succ) (fun i => (x i : K))‖ ≤ ‖tateEval (F 0) (fun i => (x i : K))‖
  by_cases hex : ∃ x, ValidX x
  · let pt (x : {x : Fin d → unitDiskSubring K // ValidX x}) :
        Fin (d + (d + 1)) → unitDiskSubring K :=
      Fin.addCases x.1 fun j =>
        ⟨tateEval (F j.succ) (fun i => (x.1 i : K)) /
          tateEval (F 0) (fun i => (x.1 i : K)), by
          show ‖tateEval (F j.succ) _ / tateEval (F 0) _‖ ≤ 1
          rw [norm_div]
          exact (div_le_one x.2.1).mpr (x.2.2 j)⟩
    let C := TateAlgebraO K (d + (d + 1))
    let J : Ideal C :=
      ⨅ x : {x : Fin d → unitDiskSubring K // ValidX x},
        RingHom.ker (tateEvalAlgHom (pt x)).toRingHom
    have hmem_J : ∀ g : C, g ∈ J ↔
        ∀ x : {x : Fin d → unitDiskSubring K // ValidX x},
          tateEval g (fun k => (pt x k : K)) = 0 := fun g => by
      simp only [J, Ideal.mem_iInf, RingHom.mem_ker]
      refine forall_congr' fun x => ?_
      change (tateEvalAlgHom (pt x) g : unitDiskSubring K) = 0 ↔ _
      exact Subtype.ext_iff
    let R := C ⧸ J
    let π : C →ₐ[unitDiskSubring K] R := Ideal.Quotient.mkₐ (unitDiskSubring K) J
    have hR_nt : Nontrivial R := by
      obtain ⟨x₀, hx₀⟩ := hex
      refine ⟨⟨0, 1, fun h => ?_⟩⟩
      have h1J : (1 : C) ∈ J := Ideal.Quotient.eq_zero_iff_mem.mp h.symm
      have hev := (hmem_J 1).mp h1J ⟨x₀, hx₀⟩
      rw [tateEval_one] at hev
      exact one_ne_zero hev
    have hR_tf : ∀ (c : unitDiskSubring K) (x : R), c ≠ 0 → c • x = 0 → x = 0 := by
      intro c x hc hcx
      obtain ⟨g, rfl⟩ := Ideal.Quotient.mk_surjective x
      have hcg : c • g ∈ J := by
        have : π (c • g) = 0 := by rw [map_smul]; exact hcx
        exact Ideal.Quotient.eq_zero_iff_mem.mp this
      refine Ideal.Quotient.eq_zero_iff_mem.mpr ((hmem_J g).mpr fun x => ?_)
      have hev := (hmem_J (c • g)).mp hcg x
      rw [Algebra.smul_def, tateEval_mul] at hev
      have hcc : tateEval (algebraMap (unitDiskSubring K) C c) (fun k => (pt x k : K)) = (c : K) :=
        tateEval_const c _
      rw [hcc] at hev
      exact (mul_eq_zero.mp hev).resolve_left (fun h => hc (Subtype.ext h))
    have hF0_nzd : ∀ x : R, π (embedLeft (F 0)) * x = 0 → x = 0 := by
      intro x hfx
      obtain ⟨g, rfl⟩ := Ideal.Quotient.mk_surjective x
      have hfg : embedLeft (F 0) * g ∈ J := by
        have : π (embedLeft (F 0) * g) = 0 := by rw [map_mul]; exact hfx
        exact Ideal.Quotient.eq_zero_iff_mem.mp this
      refine Ideal.Quotient.eq_zero_iff_mem.mpr ((hmem_J g).mpr fun y => ?_)
      have hev := (hmem_J _).mp hfg y
      rw [tateEval_mul, tateEval_embedLeft] at hev
      exact (mul_eq_zero.mp hev).resolve_left (norm_pos_iff.mp y.2.1)
    have hgraph : ∀ j : Fin (d + 1),
        π (embedLeft (F 0)) * π (tateX (Fin.natAdd d j)) = π (embedLeft (F j.succ)) := by
      intro j
      rw [← map_mul, ← sub_eq_zero, ← map_sub]
      refine Ideal.Quotient.eq_zero_iff_mem.mpr ((hmem_J _).mpr fun y => ?_)
      rw [tateEval_sub, tateEval_mul, tateEval_embedLeft, tateEval_embedLeft, tateEval_X]
      dsimp only [pt]
      rw [Fin.addCases_right]
      have hne : tateEval (F 0) (fun i => (y.1 i : K)) ≠ 0 := norm_pos_iff.mp y.2.1
      rw [mul_div_cancel₀ _ hne, sub_self]
    have _ : Nontrivial R := hR_nt
    obtain ⟨r, φ, _, hφ_inj, q, gen, hgen⟩ :=
      tate_noether_normalization π Ideal.Quotient.mk_surjective hR_tf
    have hr_le : r ≤ d :=
      dim_bound_of_tate_graph F π Ideal.Quotient.mk_surjective hR_tf hF0_nzd hgraph φ hφ_inj
        gen hgen
    let k := ResidueField K
    let Im : Ideal R := Ideal.map (algebraMap (unitDiskSubring K) R) (openDiskIdeal K)
    let Rbar := ModOpenDisk K R
    let mkIm : R →+* Rbar := Ideal.Quotient.mk Im
    have hk_lift : ∀ a ∈ openDiskIdeal K, mkIm (algebraMap (unitDiskSubring K) R a) = 0 :=
      fun a ha => Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_map_of_mem _ ha)
    have hmkIm_alg : ∀ c : unitDiskSubring K,
        mkIm (algebraMap (unitDiskSubring K) R c) = algebraMap k Rbar (residueMk K c) := fun _ =>
      (Ideal.Quotient.lift_mk (openDiskIdeal K)
        (mkIm.comp (algebraMap (unitDiskSubring K) R)) hk_lift).symm
    let φbar : MvPolynomial (Fin r) k →ₐ[k] Rbar :=
      MvPolynomial.aeval fun i => mkIm (φ (tateX i))
    have hφbar_tateRed : ∀ f : TateAlgebraO K r, φbar (tateRed f) = mkIm (φ f) :=
      modOpenDisk_aeval_tateRed φ
    let genbar : Fin q → Rbar := fun i => mkIm (gen i)
    have hgenbar : ∀ y : Rbar, ∃ cs : Fin q → MvPolynomial (Fin r) k,
        y = ∑ i : Fin q, φbar (cs i) * genbar i := by
      intro y
      obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective y
      obtain ⟨cs, hcs⟩ := hgen x
      refine ⟨fun i => tateRed (cs i), ?_⟩
      change mkIm x = _
      rw [hcs, map_sum]
      refine Finset.sum_congr rfl fun i _ => by rw [map_mul, ← hφbar_tateRed]
    let θ : MvPolynomial (Fin (d + 1)) k →ₐ[k] Rbar :=
      MvPolynomial.aeval fun j => mkIm (π (tateX (Fin.natAdd d j)))
    have hnot_inj : ¬ Function.Injective θ :=
      poly_alg_map_not_injective hr_le φbar genbar hgenbar θ
    have hex_P : ∃ P : MvPolynomial (Fin (d + 1)) k, P ≠ 0 ∧ θ P = 0 := by
      by_contra hall; push Not at hall
      apply hnot_inj
      rw [injective_iff_map_eq_zero]
      intro P hP; by_contra hne; exact hall P hne hP
    obtain ⟨P, hP_ne, hP_ker⟩ := hex_P
    have hcoeff_lift : ∀ α : Fin (d + 1) →₀ ℕ,
        ∃ c : unitDiskSubring K, residueMk K c = MvPolynomial.coeff α P :=
      fun α => Ideal.Quotient.mk_surjective (MvPolynomial.coeff α P)
    choose cLift hcLift using hcoeff_lift
    let P_lift : MvPolynomial (Fin (d + 1)) (unitDiskSubring K) :=
      ∑ α ∈ P.support, MvPolynomial.monomial α (cLift α)
    have hP_map : MvPolynomial.map (residueMk K) P_lift = P := by
      apply MvPolynomial.ext; intro α
      dsimp only [P_lift]
      rw [MvPolynomial.coeff_map, MvPolynomial.coeff_sum]
      simp_rw [MvPolynomial.coeff_monomial]
      by_cases hα : α ∈ P.support
      · rw [Finset.sum_eq_single α]
        · rw [if_pos rfl, hcLift α]
        · intro β _ hne; rw [if_neg hne]
        · intro hnot; exact absurd hα hnot
      · rw [Finset.sum_eq_zero (fun β hβ => if_neg (fun (heq : β = α) => hα (heq ▸ hβ))), map_zero,
          MvPolynomial.notMem_support_iff.mp hα]
    let P_C : C := MvPolynomial.aeval (fun j : Fin (d + 1) => tateX (Fin.natAdd d j)) P_lift
    have hPC_mk : mkIm (π P_C) = θ P := by
      rw [← hP_map]
      have hpoly_mk : ∀ q : MvPolynomial (Fin (d + 1)) (unitDiskSubring K),
          mkIm (π (MvPolynomial.aeval (fun j : Fin (d + 1) => tateX (Fin.natAdd d j)) q)) =
            θ (MvPolynomial.map (residueMk K) q) := by
        intro q
        refine MvPolynomial.induction_on (motive := fun q =>
            mkIm (π (MvPolynomial.aeval (fun j : Fin (d + 1) => tateX (Fin.natAdd d j)) q)) =
              θ (MvPolynomial.map (residueMk K) q))
          q (fun c => ?_) (fun a b ha hb => ?_) (fun a j ha => ?_)
        · rw [MvPolynomial.aeval_C, MvPolynomial.map_C, π.commutes, hmkIm_alg, MvPolynomial.aeval_C]
        · rw [map_add, map_add, map_add, map_add, map_add, ha, hb]
        · rw [map_mul, map_mul, map_mul, map_mul, map_mul, ha, MvPolynomial.aeval_X,
            MvPolynomial.map_X, MvPolynomial.aeval_X]
      exact hpoly_mk P_lift
    have hPC_Im : π P_C ∈ Im :=
      Ideal.Quotient.eq_zero_iff_mem.mp (show Ideal.Quotient.mk Im (π P_C) = 0 by
        change mkIm (π P_C) = 0; rw [hPC_mk, hP_ker])
    have hIm_eq : Im = Ideal.map π.toRingHom
        (Ideal.map (algebraMap (unitDiskSubring K) C) (openDiskIdeal K)) := by
      dsimp only [Im]
      rw [Ideal.map_map]
      congr 1
    rw [hIm_eq] at hPC_Im
    have hlift_Im : ∃ h_m ∈ Ideal.map (algebraMap (unitDiskSubring K) C) (openDiskIdeal K),
        P_C - h_m ∈ J := by
      rw [Ideal.mem_map_iff_of_surjective π.toRingHom Ideal.Quotient.mk_surjective] at hPC_Im
      obtain ⟨h_m, hh_m, heq⟩ := hPC_Im
      refine ⟨h_m, hh_m, Ideal.Quotient.eq_zero_iff_mem.mp ?_⟩
      change π (P_C - h_m) = 0
      rw [map_sub, ← show π h_m = π P_C from heq, sub_self]
    obtain ⟨h_m, hh_m, hsub_J⟩ := hlift_Im
    refine ⟨P, hP_ne, fun x h0 hle => ?_⟩
    let y : {x : Fin d → unitDiskSubring K // ValidX x} := ⟨x, h0, hle⟩
    have hev_sub : tateEval (P_C - h_m) (fun k => (pt y k : K)) = 0 :=
      (hmem_J _).mp hsub_J y
    rw [tateEval_sub, sub_eq_zero] at hev_sub
    have hhm_lt : ‖tateEval h_m (fun k => (pt y k : K))‖ < 1 := by
      have hle_id : Ideal.map (algebraMap (unitDiskSubring K) C) (openDiskIdeal K) ≤
          { carrier := {g : C | ‖tateEval g (fun k => (pt y k : K))‖ < 1}
            add_mem' := fun {a b} ha hb => by
              show ‖tateEval (a + b) _‖ < 1
              rw [tateEval_add]
              exact (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt ha hb)
            zero_mem' := by
              show ‖tateEval 0 _‖ < 1; rw [tateEval_zero, norm_zero]; exact zero_lt_one
            smul_mem' := fun c a ha => by
              show ‖tateEval (c * a) _‖ < 1
              rw [tateEval_mul, norm_mul]
              exact (mul_le_of_le_one_left (norm_nonneg _)
                (norm_tateEval_le_one c (pt y))).trans_lt ha : Ideal C } := by
        rw [Ideal.map_le_iff_le_comap]
        intro c hc
        show ‖tateEval (tateConst c) _‖ < 1
        rw [tateEval_const]
        exact hc
      exact hle_id hh_m
    have hPC_lt : ‖tateEval P_C (fun k => (pt y k : K))‖ < 1 := by rw [hev_sub]; exact hhm_lt
    have hPC_res0 : residueMk K ⟨tateEval P_C (fun k => (pt y k : K)),
        norm_tateEval_le_one P_C (pt y)⟩ = 0 :=
      (residueMk_eq_zero_iff _).mpr hPC_lt
    rw [← hPC_res0, ← hP_map]
    have hev_eq : ∀ q : MvPolynomial (Fin (d + 1)) (unitDiskSubring K),
        MvPolynomial.eval (fun j : Fin (d + 1) => residueMk K (pt y (Fin.natAdd d j)))
          (MvPolynomial.map (residueMk K) q) =
        residueMk K ⟨tateEval (MvPolynomial.aeval
            (fun j : Fin (d + 1) => tateX (Fin.natAdd d j)) q) (fun k => (pt y k : K)),
          norm_tateEval_le_one _ (pt y)⟩ := by
      intro q
      refine MvPolynomial.induction_on (motive := fun q =>
          MvPolynomial.eval (fun j : Fin (d + 1) => residueMk K (pt y (Fin.natAdd d j)))
            (MvPolynomial.map (residueMk K) q) =
          residueMk K ⟨tateEval (MvPolynomial.aeval
              (fun j : Fin (d + 1) => tateX (Fin.natAdd d j)) q) (fun k => (pt y k : K)),
            norm_tateEval_le_one _ (pt y)⟩)
        q (fun c => ?_) (fun a b ha hb => ?_) (fun a j ha => ?_)
      · rw [MvPolynomial.map_C, MvPolynomial.eval_C, MvPolynomial.aeval_C]
        congr 1; apply Subtype.ext; exact (tateEval_const c _).symm
      · rw [map_add, map_add, map_add, ha, hb, ← map_add]
        congr 1; apply Subtype.ext; exact (tateEval_add _ _ _).symm
      · rw [map_mul, map_mul, map_mul, ha, MvPolynomial.map_X, MvPolynomial.eval_X,
          MvPolynomial.aeval_X, ← map_mul]
        congr 1; apply Subtype.ext
        change (tateEval _ _ : K) * (pt y (Fin.natAdd d j) : K) =
          tateEval (_ * tateX (Fin.natAdd d j)) _
        rw [tateEval_mul, tateEval_X]
    have hpt : (fun j : Fin (d + 1) => residueMk K (pt y (Fin.natAdd d j))) =
        fun j : Fin (d + 1) => residueMk K ⟨tateEval (F j.succ) (fun i => (x i : K)) /
          tateEval (F 0) (fun i => (x i : K)), by
            show ‖tateEval (F j.succ) _ / tateEval (F 0) _‖ ≤ 1
            rw [norm_div]; exact (div_le_one h0).mpr (hle j)⟩ :=
      funext fun j => by dsimp only [pt]; rw [Fin.addCases_right]
    rw [← hpt]
    exact hev_eq P_lift
  · -- Vacuous case: no valid `x` exists, so `P = 1` works!
    refine ⟨1, one_ne_zero, fun x h0 hle => absurd ⟨x, h0, hle⟩ hex⟩

end SinglePoly


/-! ## Section 6: Homogenization, Krull Dimension Bound, and Proof of Question 2 -/

section ProofQ2

private theorem homogeneousComponent_mul {k : Type u} [CommRing k] {m : ℕ}
    (t : ℕ) (p q : MvPolynomial (Fin m) k) :
    MvPolynomial.homogeneousComponent t (p * q) =
      ∑ i ∈ Finset.range (t + 1),
        MvPolynomial.homogeneousComponent i p * MvPolynomial.homogeneousComponent (t - i) q := by
  apply MvPolynomial.ext
  intro I
  have hdeg_eq : ∀ J : Fin m →₀ ℕ, J.degree = totalDeg J := fun J => by
    change ∑ i ∈ J.support, J i = ∑ i, J i
    exact Finsupp.sum_fintype J (fun _ n => n) (fun _ => rfl)
  rw [MvPolynomial.coeff_homogeneousComponent, MvPolynomial.coeff_sum, MvPolynomial.coeff_mul,
    hdeg_eq]
  simp_rw [MvPolynomial.coeff_mul, MvPolynomial.coeff_homogeneousComponent, hdeg_eq]
  rw [Finset.sum_comm]
  by_cases hI : totalDeg I = t
  · rw [if_pos hI]
    refine Finset.sum_congr rfl fun pair hpair => ?_
    rw [mem_antidiag_iff] at hpair
    have htd : totalDeg pair.1 + totalDeg pair.2 = t := by
      rw [← hI, ← hpair]; simp only [totalDeg, Finsupp.add_apply, Finset.sum_add_distrib]
    rw [Finset.sum_eq_single (totalDeg pair.1)]
    · rw [if_pos rfl, if_pos (by omega)]
    · intro i _ hi; rw [if_neg (Ne.symm hi), zero_mul]
    · intro hnot; exact absurd (Finset.mem_range.mpr (by omega)) hnot
  · rw [if_neg hI]
    symm
    refine Finset.sum_eq_zero fun pair hpair => ?_
    rw [mem_antidiag_iff] at hpair
    have htd : totalDeg pair.1 + totalDeg pair.2 = totalDeg I := by
      rw [← hpair]; simp only [totalDeg, Finsupp.add_apply, Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun i hi => ?_
    rw [Finset.mem_range] at hi
    split_ifs with h1 h2
    · omega
    · simp
    · simp
    · simp

/-- Polynomial Noether Normalization over any field `k`. -/
private theorem poly_noether_normalization {k : Type u} [Field k] :
    ∀ {m : ℕ} {D : Type u} [CommRing D] [IsDomain D] [Algebra k D]
      (π : MvPolynomial (Fin m) k →ₐ[k] D),
      Function.Surjective π →
      ∃ (r : ℕ) (ψ : MvPolynomial (Fin r) k →ₐ[k] D),
        r ≤ m ∧ Function.Injective ψ ∧
        ∃ (q : ℕ) (gen : Fin q → D), ∀ x : D,
          ∃ coeffs : Fin q → MvPolynomial (Fin r) k, x = ∑ i : Fin q, ψ (coeffs i) * gen i
  | 0, D, _, _, _, π, hsurj => by
    refine ⟨0, π, le_rfl, ?_, 1, fun _ => 1, fun x => ?_⟩
    · rw [injective_iff_map_eq_zero]
      intro p hp
      have hp_eq : p = MvPolynomial.C (MvPolynomial.coeff 0 p) := by
        apply MvPolynomial.ext; intro I
        rw [Subsingleton.elim I 0, MvPolynomial.coeff_C, if_pos rfl]
      rw [hp_eq, MvPolynomial.C_eq_algebraMap, AlgHom.commutes] at hp
      have hc0 : MvPolynomial.coeff 0 p = 0 := by
        by_contra hne
        have h1 : (1 : D) = 0 := by
          have := congr_arg (algebraMap k D (MvPolynomial.coeff 0 p)⁻¹ * ·) hp
          rw [← map_mul, inv_mul_cancel₀ hne, map_one, mul_zero] at this
          exact this
        exact one_ne_zero h1
      rw [hp_eq, hc0, map_zero]
    · obtain ⟨p, rfl⟩ := hsurj x; exact ⟨fun _ => p, by simp⟩
  | m + 1, D, _, _, _, π, hsurj => by
    classical
    by_cases hinj : Function.Injective π
    · refine ⟨m + 1, π, le_rfl, hinj, 1, fun _ => 1, fun x => ?_⟩
      obtain ⟨p, rfl⟩ := hsurj x; exact ⟨fun _ => p, by simp⟩
    · have hex : ∃ p : MvPolynomial (Fin (m + 1)) k, p ≠ 0 ∧ π p = 0 := by
        by_contra hall; push Not at hall
        apply hinj; rw [injective_iff_map_eq_zero]
        intro p hp; by_contra hne; exact hall p hne hp
      obtain ⟨p, hp_ne, hp_ker⟩ := hex
      obtain ⟨c, s, _, hlead, hzero⟩ := exists_distinguished_poly p hp_ne
      let p1 := shearPoly c (1 : k) p
      let π' : MvPolynomial (Fin (m + 1)) k →ₐ[k] D := π.comp (shearPoly c (-1 : k))
      have hπ'_surj : Function.Surjective π' := fun x => by
        obtain ⟨h, rfl⟩ := hsurj x
        refine ⟨shearPoly c (1 : k) h, ?_⟩
        change ((π.comp (shearPoly c (-1 : k))).comp (shearPoly c (1 : k))) h = π h
        rw [AlgHom.comp_assoc, shearPoly_comp, neg_add_cancel, shearPoly_zero, AlgHom.comp_id]
      have hp1_ker : π' p1 = 0 := by
        change ((π.comp (shearPoly c (-1 : k))).comp (shearPoly c (1 : k))) p = 0
        rw [AlgHom.comp_assoc, shearPoly_comp, neg_add_cancel, shearPoly_zero, AlgHom.comp_id]
        exact hp_ker
      let embedInitP : MvPolynomial (Fin m) k →ₐ[k] MvPolynomial (Fin (m + 1)) k :=
        MvPolynomial.aeval fun i => MvPolynomial.X i.castSucc
      let π_sub : MvPolynomial (Fin m) k →ₐ[k] D := π'.comp embedInitP
      let D' : Subalgebra k D := π_sub.range
      let z : D := π' (MvPolynomial.X (Fin.last m))
      have hmon_decomp : ∀ J : Fin (m + 1) →₀ ℕ,
          π' (MvPolynomial.monomial J 1) =
            π_sub (MvPolynomial.monomial (initFinsupp J) 1) * z ^ (J (Fin.last m)) := fun J => by
        have hm : MvPolynomial.monomial J (1 : k) =
            embedInitP (MvPolynomial.monomial (initFinsupp J) 1) *
              MvPolynomial.X (Fin.last m) ^ (J (Fin.last m)) := by
          rw [MvPolynomial.monomial_eq, map_one, one_mul,
            Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Fin.prod_univ_castSucc,
            MvPolynomial.monomial_eq, map_one, one_mul,
            Finsupp.prod_fintype _ _ (fun _ => pow_zero _), map_prod]
          congr 1
          refine Finset.prod_congr rfl fun i _ => by simp [embedInitP, initFinsupp]
        rw [hm, map_mul, map_pow]; rfl
      have hzs_span : ∃ b : Fin s → D', z ^ s = ∑ i : Fin s, (b i : D) * z ^ i.val := by
        let J0 : Fin (m + 1) →₀ ℕ := Finsupp.single (Fin.last m) s
        have hJ0_mem : J0 ∈ p1.support := MvPolynomial.mem_support_iff.mpr hlead
        have hsum0 : π' p1 = 0 := hp1_ker
        rw [p1.as_sum, map_sum, ← Finset.add_sum_erase _ _ hJ0_mem] at hsum0
        have hterm0 : π' (MvPolynomial.monomial J0 (MvPolynomial.coeff J0 p1)) =
            MvPolynomial.coeff J0 p1 • z ^ s := by
          have hm : MvPolynomial.monomial J0 (MvPolynomial.coeff J0 p1) =
              MvPolynomial.C (MvPolynomial.coeff J0 p1) * MvPolynomial.X (Fin.last m) ^ s := by
            rw [MvPolynomial.monomial_eq,
              Finsupp.prod_single_index (h := fun n e => MvPolynomial.X n ^ e) (pow_zero _)]
          rw [hm, map_mul, map_pow, MvPolynomial.C_eq_algebraMap, AlgHom.commutes,
            ← Algebra.smul_def]
        rw [hterm0] at hsum0
        have hzs : z ^ s = -(MvPolynomial.coeff J0 p1)⁻¹ •
            ∑ J ∈ p1.support.erase J0,
              π' (MvPolynomial.monomial J (MvPolynomial.coeff J p1)) := by
          have h1 : MvPolynomial.coeff J0 p1 • z ^ s =
              -(∑ J ∈ p1.support.erase J0,
                π' (MvPolynomial.monomial J (MvPolynomial.coeff J p1))) :=
            eq_neg_of_add_eq_zero_left hsum0
          have h2 := congr_arg ((MvPolynomial.coeff J0 p1)⁻¹ • ·) h1
          rw [smul_smul, inv_mul_cancel₀ hlead, one_smul, smul_neg, ← neg_smul] at h2
          exact h2
        let coeff_i (i : Fin s) : D' :=
          ⟨∑ J ∈ (p1.support.erase J0).filter (fun J => J (Fin.last m) = i.val),
              (-(MvPolynomial.coeff J0 p1)⁻¹ * MvPolynomial.coeff J p1) •
                π_sub (MvPolynomial.monomial (initFinsupp J) 1),
            D'.sum_mem fun J _ => D'.smul_mem ⟨MvPolynomial.monomial (initFinsupp J) 1, rfl⟩ _⟩
        refine ⟨coeff_i, ?_⟩
        rw [hzs, Finset.smul_sum]
        have hlt_s : ∀ J ∈ p1.support.erase J0, J (Fin.last m) < s := fun J hJ => by
          have hne_c : MvPolynomial.coeff J p1 ≠ 0 :=
            MvPolynomial.mem_support_iff.mp (Finset.mem_of_mem_erase hJ)
          have hne_J : J ≠ J0 := (Finset.mem_erase.mp hJ).1
          by_contra hge; push Not at hge
          by_cases hgt : s < J (Fin.last m)
          · exact hne_c (hzero J (Or.inl hgt))
          · exact hne_c (hzero J (Or.inr ⟨by omega, hne_J⟩))
        have hfib : ∑ J ∈ p1.support.erase J0,
            (-(MvPolynomial.coeff J0 p1)⁻¹) •
              π' (MvPolynomial.monomial J (MvPolynomial.coeff J p1)) =
            ∑ i : Fin s, ∑ J ∈ (p1.support.erase J0).filter (fun J => J (Fin.last m) = i.val),
              (-(MvPolynomial.coeff J0 p1)⁻¹) •
                π' (MvPolynomial.monomial J (MvPolynomial.coeff J p1)) := by
          by_cases hs0 : s = 0
          · subst hs0
            have hempty : p1.support.erase J0 = ∅ :=
              Finset.eq_empty_of_forall_notMem fun J hJ => by have := hlt_s J hJ; omega
            simp [hempty]
          · have hs_pos : 0 < s := Nat.pos_of_ne_zero hs0
            let gIdx (J : Fin (m + 1) →₀ ℕ) : Fin s :=
              if h : J (Fin.last m) < s then ⟨J (Fin.last m), h⟩ else ⟨0, hs_pos⟩
            rw [← Finset.sum_fiberwise_of_maps_to (s := p1.support.erase J0) (t := Finset.univ)
              (g := gIdx) (fun _ _ => Finset.mem_univ _)]
            refine Finset.sum_congr rfl fun i _ => Finset.sum_congr ?_ (fun _ _ => rfl)
            ext J
            simp only [Finset.mem_filter]
            refine ⟨fun ⟨hJ, hEq⟩ => ⟨hJ, ?_⟩, fun ⟨hJ, hEq⟩ => ⟨hJ, ?_⟩⟩
            · dsimp only [gIdx] at hEq; rw [dif_pos (hlt_s J hJ)] at hEq
              exact congr_arg Fin.val hEq
            · dsimp only [gIdx]; rw [dif_pos (hlt_s J hJ)]; exact Fin.ext hEq
        rw [hfib]
        refine Finset.sum_congr rfl fun i _ => ?_
        dsimp only [coeff_i]
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun J hJ => ?_
        have hJ_last : J (Fin.last m) = i.val := (Finset.mem_filter.mp hJ).2
        have hm : MvPolynomial.monomial J (MvPolynomial.coeff J p1) =
            MvPolynomial.C (MvPolynomial.coeff J p1) * MvPolynomial.monomial J 1 := by
          rw [MvPolynomial.C_mul_monomial, mul_one]
        rw [hm, map_mul, MvPolynomial.C_eq_algebraMap, AlgHom.commutes, ← Algebra.smul_def,
          smul_smul, hmon_decomp J, hJ_last, Algebra.smul_mul_assoc]
      obtain ⟨bS, hbS⟩ := hzs_span
      have hz_pow_span : ∀ k_deg : ℕ, ∃ cs : Fin s → D',
          z ^ k_deg = ∑ i : Fin s, (cs i : D) * z ^ i.val := by
        intro k_deg
        induction k_deg using Nat.strong_induction_on with
        | h k_deg ih =>
          by_cases hlt : k_deg < s
          · refine ⟨fun i => if i.val = k_deg then 1 else 0, ?_⟩
            rw [Finset.sum_eq_single ⟨k_deg, hlt⟩]
            · simp
            · intro i _ hi
              dsimp only; rw [if_neg (fun heq => hi (Fin.ext heq))]; simp
            · intro hnot; exact absurd (Finset.mem_univ _) hnot
          · have hge : s ≤ k_deg := not_lt.mp hlt
            have hstep : ∀ i : Fin s, ∃ cs : Fin s → D',
                z ^ (k_deg - s + i.val) = ∑ j : Fin s, (cs j : D) * z ^ j.val :=
              fun i => ih (k_deg - s + i.val) (by omega)
            choose cs_i hcs_i using hstep
            refine ⟨fun j => ∑ i : Fin s, bS i * cs_i i j, ?_⟩
            have hpow : z ^ k_deg = z ^ (k_deg - s) * z ^ s := by
              rw [← pow_add, Nat.sub_add_cancel hge]
            rw [hpow, hbS, Finset.mul_sum]
            have h1 : ∀ i : Fin s, z ^ (k_deg - s) * ((bS i : D) * z ^ i.val) =
                (bS i : D) * z ^ (k_deg - s + i.val) := fun i => by rw [pow_add]; ring
            simp_rw [h1, hcs_i, Finset.mul_sum]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [AddSubmonoidClass.coe_finsetSum, Finset.sum_mul]
            refine Finset.sum_congr rfl fun i _ => by simp [mul_assoc]
      have hD_span : ∀ x : D, ∃ cs : Fin s → D',
          x = ∑ i : Fin s, (cs i : D) * z ^ i.val := by
        intro x
        obtain ⟨h, rfl⟩ := hπ'_surj x
        have hterm : ∀ J : Fin (m + 1) →₀ ℕ, ∃ cs : Fin s → D',
            π' (MvPolynomial.monomial J (MvPolynomial.coeff J h)) =
              ∑ i : Fin s, (cs i : D) * z ^ i.val := fun J => by
          obtain ⟨cs, hcs⟩ := hz_pow_span (J (Fin.last m))
          let aJ : D' := ⟨MvPolynomial.coeff J h • π_sub (MvPolynomial.monomial (initFinsupp J) 1),
            D'.smul_mem ⟨MvPolynomial.monomial (initFinsupp J) 1, rfl⟩ _⟩
          refine ⟨fun i => aJ * cs i, ?_⟩
          have hm : MvPolynomial.monomial J (MvPolynomial.coeff J h) =
              MvPolynomial.C (MvPolynomial.coeff J h) * MvPolynomial.monomial J 1 := by
            rw [MvPolynomial.C_mul_monomial, mul_one]
          rw [hm, map_mul, MvPolynomial.C_eq_algebraMap, AlgHom.commutes, ← Algebra.smul_def,
            hmon_decomp J, hcs, Finset.mul_sum, Finset.smul_sum]
          refine Finset.sum_congr rfl fun i _ => by
            dsimp only [aJ]; simp [Algebra.smul_mul_assoc, mul_assoc]
        choose csJ hcsJ using hterm
        refine ⟨fun i => ∑ J ∈ h.support, csJ J i, ?_⟩
        conv_lhs => rw [h.as_sum]
        rw [map_sum]
        simp_rw [hcsJ]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => by
          rw [AddSubmonoidClass.coe_finsetSum, Finset.sum_mul]
      obtain ⟨r, ψ', hr_le, hψ'_inj, q', gen', hgen'⟩ :=
        poly_noether_normalization (m := m) (D := D') π_sub.rangeRestrict
          (fun ⟨y, a, ha⟩ => ⟨a, Subtype.ext ha⟩)
      let ψ : MvPolynomial (Fin r) k →ₐ[k] D := D'.val.comp ψ'
      refine ⟨r, ψ, hr_le.trans (Nat.le_succ m), Subtype.val_injective.comp hψ'_inj,
        q' * s, fun idx => (gen' (finProdFinEquiv.symm idx).1 : D) *
          z ^ (finProdFinEquiv.symm idx).2.val, ?_⟩
      intro x
      obtain ⟨csD, hcsD⟩ := hD_span x
      have hcoeff_each : ∀ i : Fin s, ∃ cs : Fin q' → MvPolynomial (Fin r) k,
          (csD i : D) = ∑ j : Fin q', ψ (cs j) * (gen' j : D) := fun i => by
        obtain ⟨cs, hcs⟩ := hgen' (csD i)
        exact ⟨cs, by simpa [ψ] using congr_arg Subtype.val hcs⟩
      choose cs hcs using hcoeff_each
      refine ⟨fun idx => cs (finProdFinEquiv.symm idx).2 (finProdFinEquiv.symm idx).1, ?_⟩
      rw [hcsD]
      simp_rw [hcs, Finset.sum_mul, mul_assoc]
      rw [Finset.sum_comm, ← Fintype.sum_prod_type']
      exact (Fintype.sum_equiv finProdFinEquiv.symm
        (fun idx => ψ (cs (finProdFinEquiv.symm idx).2 (finProdFinEquiv.symm idx).1) *
          ((gen' (finProdFinEquiv.symm idx).1 : D) *
            z ^ (finProdFinEquiv.symm idx).2.val))
        (fun p => ψ (cs p.2 p.1) * ((gen' p.1 : D) * z ^ p.2.val))
        (fun _ => rfl)).symm

/-- Krull dimension bound for any domain finitely generated as a module over `k[S_1,...,S_r]`. -/
private theorem ringKrullDim_le_of_finite_inj {k : Type u} [Field k] {r q : ℕ}
    {D : Type u} [CommRing D] [IsDomain D] [Algebra k D]
    (ψ : MvPolynomial (Fin r) k →ₐ[k] D)
    (gen : Fin q → D)
    (hgen : ∀ x : D, ∃ cs : Fin q → MvPolynomial (Fin r) k, x = ∑ i : Fin q, ψ (cs i) * gen i) :
    ringKrullDim D ≤ (r : WithBot ℕ∞) := by
  classical
  let A := MvPolynomial (Fin r) k
  let algAD : Algebra A D := ψ.toRingHom.toAlgebra
  have hfin : @Module.Finite A D _ _ algAD.toModule := by
    refine ⟨⟨Finset.univ.image gen, ?_⟩⟩
    rw [eq_top_iff]
    intro x _
    obtain ⟨cs, rfl⟩ := hgen x
    refine Finset.sum_induction (fun i => ψ (cs i) * gen i) (fun y => y ∈ _)
      (fun _ _ => Submodule.add_mem _) (Submodule.zero_mem _) fun i _ => ?_
    exact Submodule.smul_mem _ (cs i)
      (Submodule.subset_span
        (Finset.mem_coe.mpr (Finset.mem_image_of_mem gen (Finset.mem_univ i))))
  have hint : @Algebra.IsIntegral A D _ _ algAD :=
    @Algebra.IsIntegral.of_finite A D _ _ algAD hfin
  let comapSpec : PrimeSpectrum D → PrimeSpectrum A :=
    fun P => ⟨P.asIdeal.comap ψ.toRingHom, Ideal.IsPrime.comap ψ.toRingHom⟩
  have hstrict : StrictMono comapSpec := by
    intro P Q hPQ
    have hle : P.asIdeal.comap ψ.toRingHom ≤ Q.asIdeal.comap ψ.toRingHom :=
      Ideal.comap_mono hPQ.le
    refine lt_of_le_of_ne hle ?_
    intro heq
    have hlt_id : P.asIdeal < Q.asIdeal := hPQ
    obtain ⟨x, hxQ, hxP⟩ := SetLike.exists_of_lt hlt_id
    obtain ⟨f0, hf0_monic, hf0_ev⟩ := hint.isIntegral x
    have hex_deg : ∃ n : ℕ, ∃ f : Polynomial A,
        f.Monic ∧ f.natDegree = n ∧ @Polynomial.aeval A D _ _ algAD x f ∈ P.asIdeal :=
      ⟨f0.natDegree, f0, hf0_monic, rfl, by
        have : @Polynomial.aeval A D _ _ algAD x f0 = 0 := hf0_ev
        rw [this]; exact P.asIdeal.zero_mem⟩
    let n₀ := Nat.find hex_deg
    obtain ⟨f, hf_monic, hf_deg, hf_P⟩ := Nat.find_spec hex_deg
    have hn₀_pos : 0 < n₀ := by
      by_contra h0
      have hn0 : f.natDegree = 0 := by omega
      have hf1 : f = 1 := Polynomial.eq_one_of_monic_natDegree_zero hf_monic hn0
      rw [hf1, map_one] at hf_P
      exact P.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ hf_P isUnit_one)
    have hsplit : Polynomial.C (f.coeff 0) + Polynomial.X * f.divX = f := by
      rw [add_comm]; exact Polynomial.X_mul_divX_add f
    have hev_split : ψ (f.coeff 0) + x * @Polynomial.aeval A D _ _ algAD x f.divX =
        @Polynomial.aeval A D _ _ algAD x f := by
      have h1 := congr_arg (@Polynomial.aeval A D _ _ algAD x) hsplit
      rw [map_add, map_mul, Polynomial.aeval_C, Polynomial.aeval_X] at h1
      exact h1
    have hc0_not_P : f.coeff 0 ∉ P.asIdeal.comap ψ.toRingHom := by
      intro hc0P
      have hmulP : x * @Polynomial.aeval A D _ _ algAD x f.divX ∈ P.asIdeal := by
        have : x * @Polynomial.aeval A D _ _ algAD x f.divX =
            @Polynomial.aeval A D _ _ algAD x f - ψ (f.coeff 0) := by
          linear_combination hev_split
        rw [this]; exact Ideal.sub_mem _ hf_P hc0P
      have hdivP : @Polynomial.aeval A D _ _ algAD x f.divX ∈ P.asIdeal :=
        (P.isPrime.mem_or_mem hmulP).resolve_left hxP
      have hdiv_deg : f.divX.natDegree = n₀ - 1 := by
        have hle_d : f.divX.natDegree ≤ n₀ - 1 :=
          Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun m hm => by
            rw [Polynomial.coeff_divX]
            exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
        have hne_lead : f.divX.coeff (n₀ - 1) = 1 := by
          rw [Polynomial.coeff_divX, show n₀ - 1 + 1 = f.natDegree by omega]
          exact hf_monic.coeff_natDegree
        have hge_d : n₀ - 1 ≤ f.divX.natDegree :=
          Polynomial.le_natDegree_of_ne_zero (by rw [hne_lead]; exact one_ne_zero)
        omega
      have hdiv_monic : f.divX.Monic := by
        rw [Polynomial.Monic, Polynomial.leadingCoeff, hdiv_deg, Polynomial.coeff_divX,
          show n₀ - 1 + 1 = f.natDegree by omega]
        exact hf_monic.coeff_natDegree
      exact Nat.find_min hex_deg (show n₀ - 1 < n₀ by omega)
        ⟨f.divX, hdiv_monic, hdiv_deg, hdivP⟩
    have hc0_Q : f.coeff 0 ∈ Q.asIdeal.comap ψ.toRingHom := by
      show ψ (f.coeff 0) ∈ Q.asIdeal
      have : ψ (f.coeff 0) = @Polynomial.aeval A D _ _ algAD x f -
          x * @Polynomial.aeval A D _ _ algAD x f.divX := by
        linear_combination hev_split
      rw [this]
      exact Ideal.sub_mem _ (hlt_id.le hf_P) (Ideal.mul_mem_right _ _ hxQ)
    have heq_id : P.asIdeal.comap ψ.toRingHom = Q.asIdeal.comap ψ.toRingHom :=
      congr_arg PrimeSpectrum.asIdeal heq
    exact hc0_not_P (heq_id ▸ hc0_Q)
  have hkrull : ringKrullDim D ≤ ringKrullDim A :=
    Order.krullDim_le_of_strictMono comapSpec hstrict
  have hA_dim : ringKrullDim A = (r : WithBot ℕ∞) := by
    dsimp only [A]
    rw [MvPolynomial.ringKrullDim_of_isNoetherianRing, ringKrullDim_eq_zero_of_field k, zero_add,
      Nat.card_fin]
  exact hkrull.trans hA_dim.le

/-- Helper: given `g * y ^ M = ∑_{m < M} d_m * y ^ m` in a `k`-algebra `L` with `g, d_m` images
of `MvPolynomial (Fin b) k` polynomials of degree `≤ M_B`, every `g ^ e * y ^ e` lies in the
`k`-span of `aeval (monomial β 1) * y ^ m` with `totalDeg β ≤ e * M_B` and `m < M`. -/
private theorem alg_dep_pow_mem_span {k : Type u} [Field k] {L : Type u} [CommRing L]
    [Algebra k L] {b : ℕ} (yB : Fin b → L) (y : L)
    (G_poly : MvPolynomial (Fin b) k) (M M_B : ℕ) (hM : 0 < M)
    (dPoly : Fin M → MvPolynomial (Fin b) k)
    (hG_deg : ∀ β ∈ G_poly.support, totalDeg β ≤ M_B)
    (hd_deg : ∀ (m : Fin M) (β : Fin b →₀ ℕ), β ∈ (dPoly m).support → totalDeg β ≤ M_B)
    (hrel : MvPolynomial.aeval yB G_poly * y ^ M =
      ∑ m : Fin M, MvPolynomial.aeval yB (dPoly m) * y ^ m.val)
    (e : ℕ) :
    (MvPolynomial.aeval yB G_poly) ^ e * y ^ e ∈
      Submodule.span k (Set.range (fun p : degLe b (e * M_B) × Fin M =>
        MvPolynomial.aeval yB (MvPolynomial.monomial p.1.1 (1 : k)) * y ^ p.2.val)) := by
  classical
  have hsupp_mul : ∀ {p₁ p₂ : MvPolynomial (Fin b) k} {L₁ L₂ : ℕ},
      (∀ β ∈ p₁.support, totalDeg β ≤ L₁) → (∀ β ∈ p₂.support, totalDeg β ≤ L₂) →
      ∀ β ∈ (p₁ * p₂).support, totalDeg β ≤ L₁ + L₂ := by
    intro p₁ p₂ L₁ L₂ h1 h2 β hβ
    have hne : MvPolynomial.coeff β (p₁ * p₂) ≠ 0 := MvPolynomial.mem_support_iff.mp hβ
    rw [MvPolynomial.coeff_mul] at hne
    obtain ⟨pr, hpr_mem, hpr_ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
    rw [mem_antidiag_iff] at hpr_mem
    have hq1 := h1 pr.1 (MvPolynomial.mem_support_iff.mpr (left_ne_zero_of_mul hpr_ne))
    have hq2 := h2 pr.2 (MvPolynomial.mem_support_iff.mpr (right_ne_zero_of_mul hpr_ne))
    have htd : totalDeg pr.1 + totalDeg pr.2 = totalDeg β := by
      rw [← hpr_mem]; simp only [totalDeg, Finsupp.add_apply, Finset.sum_add_distrib]
    omega
  have hsupp_pow : ∀ (t : ℕ), ∀ β ∈ (G_poly ^ t).support, totalDeg β ≤ t * M_B := by
    intro t
    induction t with
    | zero =>
      intro β hβ
      have hne := MvPolynomial.mem_support_iff.mp hβ
      rw [pow_zero, MvPolynomial.coeff_one] at hne
      have h0 : β = 0 := by by_contra h; exact hne (if_neg (Ne.symm h))
      rw [h0, totalDeg_zero]; exact Nat.zero_le _
    | succ t ih =>
      rw [pow_succ]
      intro β hβ
      have := hsupp_mul ih hG_deg β hβ
      linarith
  have hpoly_in : ∀ (Ldeg : ℕ) (P : MvPolynomial (Fin b) k) (m : Fin M),
      (∀ β ∈ P.support, totalDeg β ≤ Ldeg) →
      MvPolynomial.aeval yB P * y ^ m.val ∈
        Submodule.span k (Set.range (fun p : degLe b Ldeg × Fin M =>
          MvPolynomial.aeval yB (MvPolynomial.monomial p.1.1 (1 : k)) * y ^ p.2.val)) := by
    intro Ldeg P m hP
    rw [P.as_sum, map_sum, Finset.sum_mul]
    refine Submodule.sum_mem _ fun β hβ => ?_
    have hm : MvPolynomial.monomial β (MvPolynomial.coeff β P) =
        MvPolynomial.C (MvPolynomial.coeff β P) * MvPolynomial.monomial β 1 := by
      rw [MvPolynomial.C_mul_monomial, mul_one]
    rw [hm, map_mul, MvPolynomial.C_eq_algebraMap, AlgHom.commutes,
      ← Algebra.smul_def, Algebra.smul_mul_assoc]
    exact Submodule.smul_mem _ _
      (Submodule.subset_span ⟨((⟨β, mem_degLe_iff.mpr (hP β hβ)⟩ : degLe b Ldeg), m), rfl⟩)
  induction e using Nat.strong_induction_on with
  | h e ih =>
    by_cases hlt : e < M
    · rw [← map_pow]
      exact hpoly_in (e * M_B) (G_poly ^ e) ⟨e, hlt⟩ (hsupp_pow e)
    · have hge : M ≤ e := not_lt.mp hlt
      have hsplit : (MvPolynomial.aeval yB G_poly) ^ e * y ^ e =
          ∑ m : Fin M,
            MvPolynomial.aeval yB (G_poly ^ (M - 1 - m.val) * dPoly m) *
              ((MvPolynomial.aeval yB G_poly) ^ (e - M + m.val) * y ^ (e - M + m.val)) := by
        have h1 : (MvPolynomial.aeval yB G_poly) ^ e * y ^ e =
            (MvPolynomial.aeval yB G_poly) ^ (e - M) * (MvPolynomial.aeval yB G_poly) ^ (M - 1) *
              (MvPolynomial.aeval yB G_poly * y ^ M) * y ^ (e - M) := by
          have hg_exp : (e - M) + (M - 1) + 1 = e := by omega
          have hy_exp : M + (e - M) = e := by omega
          calc (MvPolynomial.aeval yB G_poly) ^ e * y ^ e
              = (MvPolynomial.aeval yB G_poly) ^ ((e - M) + (M - 1) + 1) *
                  y ^ (M + (e - M)) := by rw [hg_exp, hy_exp]
            _ = (MvPolynomial.aeval yB G_poly) ^ (e - M) *
                  (MvPolynomial.aeval yB G_poly) ^ (M - 1) *
                  (MvPolynomial.aeval yB G_poly * y ^ M) * y ^ (e - M) := by
                rw [pow_add, pow_add, pow_one, pow_add]; ring
        rw [h1, hrel, Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun m _ => ?_
        rw [map_mul, map_pow]
        have hm_exp : (M - 1 - m.val) + m.val = M - 1 := by omega
        have hgm : (MvPolynomial.aeval yB G_poly) ^ (M - 1) =
            (MvPolynomial.aeval yB G_poly) ^ (M - 1 - m.val) *
              (MvPolynomial.aeval yB G_poly) ^ m.val := by
          rw [← pow_add, hm_exp]
        rw [hgm, pow_add, pow_add]
        ring
      rw [hsplit]
      refine Submodule.sum_mem _ fun m _ => ?_
      have hih := ih (e - M + m.val) (by omega)
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hih
      · rintro _ ⟨⟨⟨β, hβ⟩, m'⟩, rfl⟩
        have hre : MvPolynomial.aeval yB (G_poly ^ (M - 1 - m.val) * dPoly m) *
            (MvPolynomial.aeval yB (MvPolynomial.monomial β (1 : k)) * y ^ m'.val) =
            MvPolynomial.aeval yB (G_poly ^ (M - 1 - m.val) * dPoly m *
              MvPolynomial.monomial β (1 : k)) * y ^ m'.val := by
          simp only [map_mul]; ring
        rw [hre]
        refine hpoly_in (e * M_B) _ m' fun γ hγ => ?_
        have hβ_le : totalDeg β ≤ (e - M + m.val) * M_B := mem_degLe_iff.mp hβ
        have hmon_d : ∀ δ ∈ (MvPolynomial.monomial β (1 : k)).support,
            totalDeg δ ≤ (e - M + m.val) * M_B := fun δ hδ => by
          have hne := MvPolynomial.mem_support_iff.mp hδ
          rw [MvPolynomial.coeff_monomial] at hne
          have : δ = β := by by_contra h; exact hne (if_neg (Ne.symm h))
          rw [this]; exact hβ_le
        have hcoef_d := hsupp_mul (hsupp_pow (M - 1 - m.val)) (hd_deg m)
        have hγ_le := hsupp_mul hcoef_d hmon_d γ hγ
        have hsum_eq : (M - 1 - m.val) * M_B + M_B + (e - M + m.val) * M_B = e * M_B := by
          have : (M - 1 - m.val) + 1 + (e - M + m.val) = e := by omega
          calc (M - 1 - m.val) * M_B + M_B + (e - M + m.val) * M_B
              = ((M - 1 - m.val) + 1 + (e - M + m.val)) * M_B := by ring
            _ = e * M_B := by rw [this]
        omega
      · rw [mul_zero]; exact Submodule.zero_mem _
      · intro a c _ _ ha hc; rw [mul_add _ a c]; exact Submodule.add_mem _ ha hc
      · intro c a _ ha; rw [Algebra.mul_smul_comm]; exact Submodule.smul_mem _ c ha

/-- Helper: product of `g ^ (I i) * yL i ^ (I i)` over any subset `s` of `rest` lies in the
degree-bounded `k`-span of monomials in `yB` times bounded powers of `yL`. -/
private theorem rest_prod_mem_span {k : Type u} [Field k] {L : Type u} [CommRing L]
    [Algebra k L] {b n : ℕ} (yB : Fin b → L) (yL : Fin (n + 1) → L)
    (rest : Finset (Fin (n + 1))) (Mi : Fin (n + 1) → ℕ) (hMi_pos : ∀ i, 0 < Mi i)
    (G_poly : MvPolynomial (Fin b) k) (M_B : ℕ)
    (dPoly : (i : Fin (n + 1)) → Fin (Mi i) → MvPolynomial (Fin b) k)
    (hG_deg : ∀ β ∈ G_poly.support, totalDeg β ≤ M_B)
    (hd_deg : ∀ i ∈ rest, ∀ (m : Fin (Mi i)) (β : Fin b →₀ ℕ),
      β ∈ (dPoly i m).support → totalDeg β ≤ M_B)
    (hrel_G : ∀ i ∈ rest, MvPolynomial.aeval yB G_poly * yL i ^ (Mi i) =
      ∑ m : Fin (Mi i), MvPolynomial.aeval yB (dPoly i m) * yL i ^ m.val)
    (I : Fin (n + 1) →₀ ℕ) (s : Finset rest) :
    ∏ i ∈ s, ((MvPolynomial.aeval yB G_poly) ^ (I i.1) * yL i.1 ^ (I i.1)) ∈
      Submodule.span k (Set.range (fun q : degLe b ((∑ i ∈ s, I i.1) * M_B) ×
          ((i : rest) → Fin (Mi i.1)) =>
        MvPolynomial.aeval yB (MvPolynomial.monomial q.1.1 (1 : k)) *
          ∏ i ∈ s, yL i.1 ^ (q.2 i).val)) := by
  classical
  refine Finset.induction_on s ?_ ?_
  · exact Submodule.subset_span
      ⟨((⟨0, mem_degLe_iff.mpr (by simp [totalDeg_zero])⟩ : degLe b _),
        fun i => ⟨0, hMi_pos i.1⟩), by simp⟩
  · intro i₀ t hi₀ iht
    rw [Finset.prod_insert hi₀]
    have hfac := alg_dep_pow_mem_span yB (yL i₀.1) G_poly (Mi i₀.1) M_B (hMi_pos i₀.1)
      (dPoly i₀.1) hG_deg (hd_deg i₀.1 i₀.2) (hrel_G i₀.1 i₀.2) (I i₀.1)
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hfac
    · rintro _ ⟨⟨⟨β₁, hβ₁⟩, m₁⟩, rfl⟩
      refine Submodule.span_induction ?_ ?_ ?_ ?_ iht
      · rintro _ ⟨⟨⟨β₂, hβ₂⟩, f₂⟩, rfl⟩
        have hβ_sum : totalDeg (β₁ + β₂) ≤ (∑ i ∈ insert i₀ t, I i.1) * M_B := by
          have h1 := mem_degLe_iff.mp hβ₁
          have h2 := mem_degLe_iff.mp hβ₂
          have htd : totalDeg (β₁ + β₂) = totalDeg β₁ + totalDeg β₂ := by
            simp only [totalDeg, Finsupp.add_apply, Finset.sum_add_distrib]
          rw [Finset.sum_insert hi₀, add_mul, htd]; omega
        refine Submodule.subset_span
          ⟨((⟨β₁ + β₂, mem_degLe_iff.mpr hβ_sum⟩ :
              degLe b ((∑ i ∈ insert i₀ t, I i.1) * M_B)),
            Function.update f₂ i₀ m₁), ?_⟩
        dsimp only
        have hmon : MvPolynomial.aeval yB (MvPolynomial.monomial (β₁ + β₂) (1 : k)) =
            MvPolynomial.aeval yB (MvPolynomial.monomial β₁ (1 : k)) *
              MvPolynomial.aeval yB (MvPolynomial.monomial β₂ (1 : k)) := by
          rw [← map_mul, MvPolynomial.monomial_mul, mul_one]
        rw [Finset.prod_insert hi₀, Function.update_self, hmon]
        have hprod_eq : ∏ x ∈ t, yL x.1 ^ (Function.update f₂ i₀ m₁ x).val =
            ∏ x ∈ t, yL x.1 ^ (f₂ x).val :=
          Finset.prod_congr rfl fun x hx => by
            have hne : x ≠ i₀ := fun heq => hi₀ (heq ▸ hx)
            rw [Function.update_of_ne hne]
        rw [hprod_eq]; ring
      · rw [mul_zero]; exact Submodule.zero_mem _
      · intro a b _ _ ha hb; rw [mul_add _ a b]; exact Submodule.add_mem _ ha hb
      · intro c a _ ha; rw [Algebra.mul_smul_comm]; exact Submodule.smul_mem _ c ha
    · rw [zero_mul]; exact Submodule.zero_mem _
    · intro a b _ _ ha hb; rw [add_mul a b]; exact Submodule.add_mem _ ha hb
    · intro c a _ ha; rw [Algebra.smul_mul_assoc]; exact Submodule.smul_mem _ c ha

/-- Helper: every monomial `g ^ L_deg * ∏ xD i ^ (I i)` of degree `≤ L_deg` lies in the
degree-bounded `k`-span indexed by `Fin (L_deg + 1) × degLe B.card (L_deg * (M_B + 1)) × ...`. -/
private theorem mon_xD_mem_span {k : Type u} [Field k] {L : Type u} [CommRing L]
    [Algebra k L] {n : ℕ} (j₀ : Fin (n + 1)) (B : Finset (Fin (n + 1)))
    (hB_sub : B ⊆ Finset.univ.erase j₀) (eB : Fin B.card ≃ B)
    (xD yL : Fin (n + 1) → L)
    (hxD_eq : ∀ i : Fin (n + 1), xD i = xD j₀ * yL i)
    (hyL_j₀ : yL j₀ = 1)
    (Mi : Fin (n + 1) → ℕ) (hMi_pos : ∀ i, 0 < Mi i)
    (G_poly : MvPolynomial (Fin B.card) k) (M_B : ℕ)
    (dPoly : (i : Fin (n + 1)) → Fin (Mi i) → MvPolynomial (Fin B.card) k)
    (hG_deg : ∀ β ∈ G_poly.support, totalDeg β ≤ M_B)
    (hd_deg : ∀ i ∈ Finset.univ.erase j₀ \ B, ∀ (m : Fin (Mi i)) (β : Fin B.card →₀ ℕ),
      β ∈ (dPoly i m).support → totalDeg β ≤ M_B)
    (hrel_G : ∀ i ∈ Finset.univ.erase j₀ \ B,
      MvPolynomial.aeval (fun t => yL (eB t).1) G_poly * yL i ^ (Mi i) =
        ∑ m : Fin (Mi i), MvPolynomial.aeval (fun t => yL (eB t).1) (dPoly i m) * yL i ^ m.val)
    (L_deg : ℕ) (I : Fin (n + 1) →₀ ℕ) (hI : totalDeg I ≤ L_deg) :
    let rest := Finset.univ.erase j₀ \ B
    let yB : Fin B.card → L := fun t => yL (eB t).1
    (MvPolynomial.aeval yB G_poly) ^ L_deg * ∏ i : Fin (n + 1), xD i ^ (I i) ∈
      Submodule.span k (Set.range (fun p : Fin (L_deg + 1) ×
          degLe B.card (L_deg * (M_B + 1)) × ((i : rest) → Fin (Mi i.1)) =>
        xD j₀ ^ p.1.val * MvPolynomial.aeval yB (MvPolynomial.monomial p.2.1.1 (1 : k)) *
          ∏ i : rest, yL i.1 ^ (p.2.2 i).val)) := by
  classical
  intro rest yB
  have hprod_split : ∏ i : Fin (n + 1), xD i ^ (I i) =
      xD j₀ ^ totalDeg I * (∏ b : Fin B.card, yB b ^ (I (eB b).1)) *
        ∏ i : rest, yL i.1 ^ (I i.1) := by
    have h1 : ∏ i : Fin (n + 1), xD i ^ (I i) =
        xD j₀ ^ totalDeg I * ∏ i : Fin (n + 1), yL i ^ (I i) := by
      have hstep : ∏ i : Fin (n + 1), xD i ^ (I i) =
          ∏ i : Fin (n + 1), (xD j₀ ^ (I i) * yL i ^ (I i)) :=
        Finset.prod_congr rfl fun i _ => by rw [hxD_eq i, mul_pow]
      rw [hstep, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]; rfl
    rw [h1, mul_assoc]
    congr 1
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ j₀), hyL_j₀, one_pow, one_mul]
    have hunion : Finset.univ.erase j₀ = B ∪ rest :=
      (Finset.union_sdiff_of_subset hB_sub).symm
    rw [hunion, Finset.prod_union disjoint_sdiff_self_right]
    congr 1
    · rw [← Finset.prod_coe_sort B]
      exact (Fintype.prod_equiv eB (fun t => yB t ^ I (eB t).1)
        (fun b => yL b.1 ^ I b.1) (fun _ => rfl)).symm
    · exact (Finset.prod_coe_sort rest (fun i => yL i ^ I i)).symm
  let sumRest : ℕ := ∑ i : rest, I i.1
  let sumB : ℕ := ∑ b : Fin B.card, I (eB b).1
  have hsum_le : sumB + sumRest ≤ totalDeg I := by
    have hdisj : Disjoint B rest := disjoint_sdiff_self_right
    have h1 : (∑ i ∈ B, I i) + (∑ i ∈ rest, I i) = ∑ i ∈ B ∪ rest, I i :=
      (Finset.sum_union hdisj).symm
    have h2 : ∑ i ∈ B ∪ rest, I i ≤ ∑ i : Fin (n + 1), I i :=
      Finset.sum_le_sum_of_subset (Finset.subset_univ _)
    have hB_eq : sumB = ∑ i ∈ B, I i := by
      rw [← Finset.sum_coe_sort B]
      exact Fintype.sum_equiv eB (fun t => I (eB t).1) (fun b => I b.1) (fun _ => rfl)
    have hR_eq : sumRest = ∑ i ∈ rest, I i := Finset.sum_coe_sort rest (fun i => I i)
    rw [hB_eq, hR_eq, h1]; exact h2
  have hrest_all := rest_prod_mem_span yB yL rest Mi hMi_pos G_poly M_B dPoly hG_deg hd_deg
    hrel_G I Finset.univ
  rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum] at hrest_all
  let remG : ℕ := L_deg - sumRest
  have hL_split : (MvPolynomial.aeval yB G_poly) ^ L_deg * ∏ i : Fin (n + 1), xD i ^ (I i) =
      xD j₀ ^ totalDeg I *
        (MvPolynomial.aeval yB (G_poly ^ remG *
          MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm fun b => I (eB b).1) 1)) *
        ((MvPolynomial.aeval yB G_poly) ^ sumRest * ∏ i : rest, yL i.1 ^ (I i.1)) := by
    rw [hprod_split, map_mul, map_pow]
    have hmonB : MvPolynomial.aeval yB
        (MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm fun b => I (eB b).1) (1 : k)) =
        ∏ b : Fin B.card, yB b ^ (I (eB b).1) := by
      rw [MvPolynomial.monomial_eq, map_one, one_mul,
        Finsupp.prod_fintype _ _ (fun _ => pow_zero _), map_prod]
      refine Finset.prod_congr rfl fun b _ => by simp
    rw [hmonB]
    have hpowG : (MvPolynomial.aeval yB G_poly) ^ L_deg =
        (MvPolynomial.aeval yB G_poly) ^ remG * (MvPolynomial.aeval yB G_poly) ^ sumRest := by
      rw [← pow_add, Nat.sub_add_cancel (by omega)]
    rw [hpowG]; ring
  rw [hL_split]
  have hsupp_powG : ∀ t : ℕ, ∀ β ∈ (G_poly ^ t).support, totalDeg β ≤ t * M_B := by
    intro t
    induction t with
    | zero =>
      intro β hβ
      have hne := MvPolynomial.mem_support_iff.mp hβ
      rw [pow_zero, MvPolynomial.coeff_one] at hne
      have : β = 0 := by by_contra h; exact hne (if_neg (Ne.symm h))
      rw [this, totalDeg_zero]; exact Nat.zero_le _
    | succ t iht =>
      rw [pow_succ]
      intro β hβ
      have hne := MvPolynomial.mem_support_iff.mp hβ
      rw [MvPolynomial.coeff_mul] at hne
      obtain ⟨pr, hpr_m, hpr_ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
      rw [mem_antidiag_iff] at hpr_m
      have h1 := iht pr.1 (MvPolynomial.mem_support_iff.mpr (left_ne_zero_of_mul hpr_ne))
      have h2 := hG_deg pr.2 (MvPolynomial.mem_support_iff.mpr (right_ne_zero_of_mul hpr_ne))
      have htd : totalDeg pr.1 + totalDeg pr.2 = totalDeg β := by
        rw [← hpr_m]; simp only [totalDeg, Finsupp.add_apply, Finset.sum_add_distrib]
      linarith
  let P_front := G_poly ^ remG *
    MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm fun b => I (eB b).1) (1 : k)
  have hP_front_deg : ∀ β ∈ P_front.support, totalDeg β ≤ remG * M_B + sumB := by
    intro β hβ
    have hne := MvPolynomial.mem_support_iff.mp hβ
    rw [MvPolynomial.coeff_mul] at hne
    obtain ⟨pr, hpr_m, hpr_ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
    rw [mem_antidiag_iff] at hpr_m
    have h1 := hsupp_powG remG pr.1
      (MvPolynomial.mem_support_iff.mpr (left_ne_zero_of_mul hpr_ne))
    have h2 : pr.2 = Finsupp.equivFunOnFinite.symm fun b => I (eB b).1 := by
      have hm := right_ne_zero_of_mul hpr_ne
      rw [MvPolynomial.coeff_monomial] at hm
      by_contra h; exact hm (if_neg (Ne.symm h))
    have htd : totalDeg pr.1 + totalDeg pr.2 = totalDeg β := by
      rw [← hpr_m]; simp only [totalDeg, Finsupp.add_apply, Finset.sum_add_distrib]
    have htd2 : totalDeg pr.2 = sumB := by rw [h2]; simp [totalDeg, sumB]
    omega
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hrest_all
  · rintro _ ⟨⟨⟨β₂, hβ₂⟩, f₂⟩, rfl⟩
    change xD j₀ ^ totalDeg I * MvPolynomial.aeval yB P_front *
        (MvPolynomial.aeval yB (MvPolynomial.monomial β₂ (1 : k)) *
          ∏ i : rest, yL i.1 ^ (f₂ i).val) ∈ _
    have hre : xD j₀ ^ totalDeg I * MvPolynomial.aeval yB P_front *
        (MvPolynomial.aeval yB (MvPolynomial.monomial β₂ (1 : k)) *
          ∏ i : rest, yL i.1 ^ (f₂ i).val) =
        xD j₀ ^ totalDeg I *
          MvPolynomial.aeval yB (P_front * MvPolynomial.monomial β₂ (1 : k)) *
          ∏ i : rest, yL i.1 ^ (f₂ i).val := by
      simp only [map_mul]; ring
    rw [hre]
    set Q_tot := P_front * MvPolynomial.monomial β₂ (1 : k)
    rw [Q_tot.as_sum, map_sum, Finset.mul_sum, Finset.sum_mul]
    refine Submodule.sum_mem _ fun γ hγ => ?_
    have hγ_le : totalDeg γ ≤ L_deg * (M_B + 1) := by
      have hne := MvPolynomial.mem_support_iff.mp hγ
      rw [MvPolynomial.coeff_mul] at hne
      obtain ⟨pr, hpr_m, hpr_ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
      rw [mem_antidiag_iff] at hpr_m
      have h1 := hP_front_deg pr.1
        (MvPolynomial.mem_support_iff.mpr (left_ne_zero_of_mul hpr_ne))
      have h2 : pr.2 = β₂ := by
        have hm := right_ne_zero_of_mul hpr_ne
        rw [MvPolynomial.coeff_monomial] at hm
        by_contra h; exact hm (if_neg (Ne.symm h))
      have htd : totalDeg pr.1 + totalDeg pr.2 = totalDeg γ := by
        rw [← hpr_m]; simp only [totalDeg, Finsupp.add_apply, Finset.sum_add_distrib]
      rw [h2] at htd
      have hβ₂_le : totalDeg β₂ ≤ sumRest * M_B := mem_degLe_iff.mp hβ₂
      have hrem_eq : remG + sumRest = L_deg := by dsimp only [remG]; omega
      have hsumB_le : sumB ≤ L_deg := by omega
      nlinarith
    have hm : MvPolynomial.monomial γ (MvPolynomial.coeff γ Q_tot) =
        MvPolynomial.C (MvPolynomial.coeff γ Q_tot) * MvPolynomial.monomial γ (1 : k) := by
      rw [MvPolynomial.C_mul_monomial, mul_one]
    rw [hm, map_mul, MvPolynomial.aeval_C, ← Algebra.smul_def, Algebra.mul_smul_comm,
      Algebra.smul_mul_assoc]
    exact Submodule.smul_mem _ _ (Submodule.subset_span
      ⟨(⟨totalDeg I, Nat.lt_succ_of_le hI⟩,
        (⟨γ, mem_degLe_iff.mpr hγ_le⟩ : degLe B.card (L_deg * (M_B + 1))), f₂), rfl⟩)
  · rw [mul_zero]; exact Submodule.zero_mem _
  · intro a b _ _ ha hb; rw [mul_add _ a b]; exact Submodule.add_mem _ ha hb
  · intro c a _ ha; rw [Algebra.mul_smul_comm]; exact Submodule.smul_mem _ c ha

/-- Extracts a maximal algebraically independent subset `B ⊆ univ.erase j₀` of size `≤ d`
together with polynomial dependence relations over `B` for every remaining coordinate. -/
private theorem exists_alg_basis_and_rels {k : Type u} [Field k] {L : Type u} [Field L]
    [Algebra k L] {d n : ℕ} (j₀ : Fin (n + 1)) (yL : Fin (n + 1) → L)
    (halg_dep_d1 : ∀ (σ : Fin (d + 1) → Fin (n + 1)), (∀ t : Fin (d + 1), σ t ≠ j₀) →
      ∃ P : MvPolynomial (Fin (d + 1)) k, P ≠ 0 ∧
        MvPolynomial.aeval (fun t => yL (σ t)) P = 0) :
    ∃ (B : Finset (Fin (n + 1))) (eB : Fin B.card ≃ B),
      B ⊆ Finset.univ.erase j₀ ∧ B.card ≤ d ∧
      Function.Injective (MvPolynomial.aeval (fun t => yL (eB t).1) :
        MvPolynomial (Fin B.card) k →ₐ[k] L) ∧
      ∀ i ∈ (Finset.univ.erase j₀) \ B,
        ∃ (M_i : ℕ) (cLead : MvPolynomial (Fin B.card) k)
          (cLow : Fin M_i → MvPolynomial (Fin B.card) k),
          0 < M_i ∧ cLead ≠ 0 ∧
          MvPolynomial.aeval (fun t => yL (eB t).1) cLead * yL i ^ M_i =
            ∑ m : Fin M_i, MvPolynomial.aeval (fun t => yL (eB t).1) (cLow m) * yL i ^ m.val := by
  classical
  let candidates : Finset (Finset (Fin (n + 1))) :=
    (Finset.univ.erase j₀).powerset.filter fun B =>
      Function.Injective (MvPolynomial.aeval (fun b : B => yL b.1) : MvPolynomial B k →ₐ[k] L)
  have hempty_cand : (∅ : Finset (Fin (n + 1))) ∈ candidates := by
    rw [Finset.mem_filter, Finset.mem_powerset]
    refine ⟨Finset.empty_subset _, ?_⟩
    rw [injective_iff_map_eq_zero]
    intro p hp
    have hp_eq : p = MvPolynomial.C (MvPolynomial.coeff 0 p) := by
      apply MvPolynomial.ext; intro I
      rw [Subsingleton.elim I 0, MvPolynomial.coeff_C, if_pos rfl]
    rw [hp_eq, MvPolynomial.aeval_C] at hp
    have hc0 : MvPolynomial.coeff 0 p = 0 := (algebraMap k L).injective (by rw [hp, map_zero])
    rw [hp_eq, hc0, map_zero]
  obtain ⟨B, hB_cand, hB_max⟩ :=
    Finset.exists_max_image candidates Finset.card ⟨∅, hempty_cand⟩
  have hB_sub : B ⊆ Finset.univ.erase j₀ :=
    Finset.mem_powerset.mp (Finset.mem_filter.mp hB_cand).1
  have hB_inj : Function.Injective
      (MvPolynomial.aeval (fun b : B => yL b.1) : MvPolynomial B k →ₐ[k] L) :=
    (Finset.mem_filter.mp hB_cand).2
  have hB_card_le : B.card ≤ d := by
    by_contra hgt
    have hge : d + 1 ≤ B.card := by omega
    let eB : Fin B.card ≃ B := (Fintype.equivFinOfCardEq (Fintype.card_coe B)).symm
    let σ : Fin (d + 1) → Fin (n + 1) := fun t => (eB ⟨t.val, lt_of_lt_of_le t.2 hge⟩).1
    have hσ_ne : ∀ t : Fin (d + 1), σ t ≠ j₀ := fun t =>
      (Finset.mem_erase.mp (hB_sub (eB ⟨t.val, lt_of_lt_of_le t.2 hge⟩).2)).1
    obtain ⟨P, hP_ne, hP_ev⟩ := halg_dep_d1 σ hσ_ne
    let liftP : MvPolynomial (Fin (d + 1)) k →ₐ[k] MvPolynomial B k :=
      MvPolynomial.rename fun t => eB ⟨t.val, lt_of_lt_of_le t.2 hge⟩
    have hlift_inj : Function.Injective liftP := by
      refine MvPolynomial.rename_injective _ fun t₁ t₂ h => ?_
      exact Fin.ext (congr_arg (Fin.val : Fin B.card → ℕ) (eB.injective h))
    have hP_lift_ev : MvPolynomial.aeval (fun b : B => yL b.1) (liftP P) = 0 := by
      dsimp only [liftP]; rw [MvPolynomial.aeval_rename]; exact hP_ev
    exact hP_ne (hlift_inj (by rw [map_zero]; exact hB_inj (by rw [hP_lift_ev, map_zero])))
  let eB : Fin B.card ≃ B := (Fintype.equivFinOfCardEq (Fintype.card_coe B)).symm
  let yB : Fin B.card → L := fun t => yL (eB t).1
  have hyB_inj : Function.Injective
      (MvPolynomial.aeval yB : MvPolynomial (Fin B.card) k →ₐ[k] L) := by
    have hcomp : (MvPolynomial.aeval yB : MvPolynomial (Fin B.card) k →ₐ[k] L) =
        (MvPolynomial.aeval (fun b : B => yL b.1)).comp (MvPolynomial.rename eB) := by
      apply MvPolynomial.algHom_ext; intro t; simp [yB]
    rw [hcomp]
    exact hB_inj.comp (MvPolynomial.rename_injective eB eB.injective)
  refine ⟨B, eB, hB_sub, hB_card_le, hyB_inj, ?_⟩
  intro i hi
  have hi_er : i ∈ Finset.univ.erase j₀ := (Finset.mem_sdiff.mp hi).1
  have hi_notB : i ∉ B := (Finset.mem_sdiff.mp hi).2
  let B' : Finset (Fin (n + 1)) := insert i B
  have hB'_sub : B' ⊆ Finset.univ.erase j₀ := Finset.insert_subset_iff.mpr ⟨hi_er, hB_sub⟩
  have hB'_not : B' ∉ candidates := by
    intro hm
    have hle := hB_max B' hm
    rw [Finset.card_insert_of_notMem hi_notB] at hle; omega
  have hnot_inj : ¬ Function.Injective
      (MvPolynomial.aeval (fun b : B' => yL b.1) : MvPolynomial B' k →ₐ[k] L) :=
    fun hind => hB'_not (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hB'_sub, hind⟩)
  have hexQ : ∃ Q : MvPolynomial B' k, Q ≠ 0 ∧
      MvPolynomial.aeval (fun b : B' => yL b.1) Q = 0 := by
    by_contra hall; push Not at hall
    apply hnot_inj; rw [injective_iff_map_eq_zero]
    intro Q hQ; by_contra hne; exact hall Q hne hQ
  obtain ⟨Q, hQ_ne, hQ_ev⟩ := hexQ
  let iIdx : B' := ⟨i, Finset.mem_insert_self i B⟩
  let Mi : ℕ := Q.support.sup fun J => J iIdx
  let projB (J : B' →₀ ℕ) : Fin B.card →₀ ℕ :=
    Finsupp.equivFunOnFinite.symm fun t => J ⟨(eB t).1, Finset.mem_insert_of_mem (eB t).2⟩
  let coeffPoly (m : ℕ) : MvPolynomial (Fin B.card) k :=
    ∑ J ∈ Q.support.filter (fun J => J iIdx = m),
      MvPolynomial.monomial (projB J) (MvPolynomial.coeff J Q)
  have hQ_decomp : MvPolynomial.aeval (fun b : B' => yL b.1) Q =
      ∑ m ∈ Finset.range (Mi + 1), MvPolynomial.aeval yB (coeffPoly m) * yL i ^ m := by
    conv_lhs => rw [Q.as_sum]
    rw [map_sum]
    rw [← Finset.sum_fiberwise_of_maps_to (s := Q.support) (t := Finset.range (Mi + 1))
      (g := fun J => J iIdx) (fun J hJ => Finset.mem_range.mpr
        (Nat.lt_succ_of_le (Finset.le_sup (f := fun J : B' →₀ ℕ => J iIdx) hJ)))]
    refine Finset.sum_congr rfl fun m _ => ?_
    dsimp only [coeffPoly]
    rw [map_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun J hJ => ?_
    have hJi : J iIdx = m := (Finset.mem_filter.mp hJ).2
    rw [MvPolynomial.monomial_eq, MvPolynomial.monomial_eq, map_mul, map_mul,
      MvPolynomial.aeval_C, MvPolynomial.aeval_C,
      Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
      Finsupp.prod_fintype _ _ (fun _ => pow_zero _), map_prod, map_prod, mul_assoc]
    congr 1
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ iIdx), map_pow, MvPolynomial.aeval_X,
      hJi, mul_comm]
    congr 1
    symm
    refine Finset.prod_bij (fun t _ => ⟨(eB t).1, Finset.mem_insert_of_mem (eB t).2⟩)
      ?_ ?_ ?_ ?_
    · intro t _
      refine Finset.mem_erase.mpr ⟨fun heq => hi_notB ?_, Finset.mem_univ _⟩
      have hval : (eB t).1 = i := congr_arg Subtype.val heq
      exact hval ▸ (eB t).2
    · intro t₁ _ t₂ _ h
      exact eB.injective (Subtype.ext (congr_arg (Subtype.val : B' → Fin (n + 1)) h))
    · intro b hb
      have hb_ne : b ≠ iIdx := (Finset.mem_erase.mp hb).1
      have hb_B : b.1 ∈ B := by
        rcases Finset.mem_insert.mp b.2 with hbi | hmem
        · exfalso; exact hb_ne (Subtype.ext hbi)
        · exact hmem
      exact ⟨eB.symm ⟨b.1, hb_B⟩, Finset.mem_univ _, Subtype.ext (by simp)⟩
    · intro t _
      rw [map_pow, map_pow, MvPolynomial.aeval_X, MvPolynomial.aeval_X]
      simp [projB, yB]
  have hlead_ne : coeffPoly Mi ≠ 0 := by
    obtain ⟨Jstar, hJstar_mem, hJstar_max⟩ :=
      Finset.exists_max_image Q.support (fun J => J iIdx)
        (MvPolynomial.support_nonempty.mpr hQ_ne)
    have hJstar_eq : Jstar iIdx = Mi := le_antisymm
      (Finset.le_sup (f := fun J : B' →₀ ℕ => J iIdx) hJstar_mem)
      (Finset.sup_le fun J hJ => hJstar_max J hJ)
    intro h0
    have hc0 := congr_arg (MvPolynomial.coeff (projB Jstar)) h0
    rw [MvPolynomial.coeff_zero, MvPolynomial.coeff_sum] at hc0
    simp_rw [MvPolynomial.coeff_monomial] at hc0
    rw [Finset.sum_eq_single Jstar] at hc0
    · rw [if_pos rfl] at hc0
      exact MvPolynomial.mem_support_iff.mp hJstar_mem hc0
    · intro J hJ hJne
      rw [if_neg]
      intro hp_eq
      apply hJne
      ext b
      rcases Finset.mem_insert.mp b.2 with hbi | hbB
      · have hb_eq : b = iIdx := Subtype.ext hbi
        rw [hb_eq, (Finset.mem_filter.mp hJ).2, hJstar_eq]
      · have h1 := congr_arg (fun a : Fin B.card →₀ ℕ => a (eB.symm ⟨b.1, hbB⟩)) hp_eq
        simpa [projB] using h1
    · intro hnot
      exact absurd (Finset.mem_filter.mpr ⟨hJstar_mem, hJstar_eq⟩) hnot
  have hMi_pos : 0 < Mi := by
    by_contra h0
    have hMi0 : Mi = 0 := by omega
    rw [hMi0, zero_add, Finset.range_one, Finset.sum_singleton, pow_zero, mul_one] at hQ_decomp
    rw [hQ_ev] at hQ_decomp
    exact hlead_ne (hyB_inj (by rw [hMi0, ← hQ_decomp, map_zero]))
  refine ⟨Mi, coeffPoly Mi, fun m => -coeffPoly m.val, hMi_pos, hlead_ne, ?_⟩
  rw [Finset.sum_range_succ] at hQ_decomp
  rw [hQ_ev] at hQ_decomp
  have h1 : MvPolynomial.aeval yB (coeffPoly Mi) * yL i ^ Mi =
      -(∑ m ∈ Finset.range Mi, MvPolynomial.aeval yB (coeffPoly m) * yL i ^ m) :=
    eq_neg_of_add_eq_zero_right hQ_decomp.symm
  rw [h1, ← Finset.sum_neg_distrib]
  change ∑ x ∈ Finset.range Mi, -(MvPolynomial.aeval yB (coeffPoly x) * yL i ^ x) =
    ∑ m : Fin Mi, MvPolynomial.aeval yB (-coeffPoly m.val) * yL i ^ m.val
  rw [Finset.sum_range]
  refine Finset.sum_congr rfl fun m _ => by rw [map_neg, neg_mul]

/-- Generic transcendence-degree bound: if `D = k[X_0,...,X_n] ⧸ P₀` is a domain with `X j₀ ∉ P₀`,
every `(d + 1)`-tuple of ratios `X_i / X_{j₀}` (`i ≠ j₀`) in `L = FractionRing D` is algebraically
dependent over `k`, and `ψ : k[S_0,...,S_{r-1}] ↪ D` is injective, then `r ≤ d + 1`. -/
private theorem trdeg_bound_of_dep_d1 {k : Type u} [Field k] {d n r : ℕ}
    (P₀ : Ideal (MvPolynomial (Fin (n + 1)) k)) [P₀.IsPrime]
    (j₀ : Fin (n + 1)) (hj₀ : MvPolynomial.X j₀ ∉ P₀)
    (ψ : MvPolynomial (Fin r) k →ₐ[k] (MvPolynomial (Fin (n + 1)) k ⧸ P₀))
    (hψ_inj : Function.Injective ψ)
    (halg_dep_d1 :
      let D := MvPolynomial (Fin (n + 1)) k ⧸ P₀
      let L := FractionRing D
      let ιL : D →ₐ[k] L := IsScalarTower.toAlgHom k D L
      let xD (i : Fin (n + 1)) : L := ιL (Ideal.Quotient.mk P₀ (MvPolynomial.X i))
      let yL (i : Fin (n + 1)) : L := xD i / xD j₀
      ∀ (σ : Fin (d + 1) → Fin (n + 1)), (∀ t : Fin (d + 1), σ t ≠ j₀) →
        ∃ P : MvPolynomial (Fin (d + 1)) k, P ≠ 0 ∧
          MvPolynomial.aeval (fun t => yL (σ t)) P = 0) :
    r ≤ d + 1 := by
  classical
  let D := MvPolynomial (Fin (n + 1)) k ⧸ P₀
  let L := FractionRing D
  let ιL : D →ₐ[k] L := IsScalarTower.toAlgHom k D L
  have hιL_inj : Function.Injective ιL := IsFractionRing.injective D L
  let xD (i : Fin (n + 1)) : L := ιL (Ideal.Quotient.mk P₀ (MvPolynomial.X i))
  have hxj₀_ne : xD j₀ ≠ 0 := by
    intro h0
    have h1 : Ideal.Quotient.mk P₀ (MvPolynomial.X j₀) = 0 :=
      hιL_inj (by change xD j₀ = ιL 0; rw [h0, map_zero])
    exact hj₀ (Ideal.Quotient.eq_zero_iff_mem.mp h1)
  let yL (i : Fin (n + 1)) : L := xD i / xD j₀
  have hxD_eq : ∀ i : Fin (n + 1), xD i = xD j₀ * yL i := fun i => by
    dsimp only [yL]; rw [mul_div_cancel₀ _ hxj₀_ne]
  have hyL_j₀ : yL j₀ = 1 := div_self hxj₀_ne
  obtain ⟨B, eB, hB_sub, hB_card_le, hyB_inj, hrel_each⟩ :=
    exists_alg_basis_and_rels j₀ yL halg_dep_d1
  let yB : Fin B.card → L := fun t => yL (eB t).1
  let rest : Finset (Fin (n + 1)) := (Finset.univ.erase j₀) \ B
  have hrel_tot : ∀ i : Fin (n + 1), ∃ (M_i : ℕ) (cLead : MvPolynomial (Fin B.card) k)
      (cLow : Fin M_i → MvPolynomial (Fin B.card) k),
      0 < M_i ∧ cLead ≠ 0 ∧
      (i ∈ rest → MvPolynomial.aeval yB cLead * yL i ^ M_i =
        ∑ m : Fin M_i, MvPolynomial.aeval yB (cLow m) * yL i ^ m.val) := by
    intro i
    by_cases hi : i ∈ rest
    · obtain ⟨Mi, cL, cLow, hMi, hcL, hrel⟩ := hrel_each i hi
      exact ⟨Mi, cL, cLow, hMi, hcL, fun _ => hrel⟩
    · exact ⟨1, 1, fun _ => 0, zero_lt_one, one_ne_zero, fun h => absurd h hi⟩
  choose Mi cLead cLow hMi_pos hcLead_ne hrel_i using hrel_tot
  let G_poly : MvPolynomial (Fin B.card) k := ∏ i ∈ rest, cLead i
  have hG_ne : G_poly ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ => hcLead_ne i
  have hg_ne : MvPolynomial.aeval yB G_poly ≠ 0 :=
    fun h0 => hG_ne (hyB_inj (by rw [h0, map_zero]))
  let dPoly (i : Fin (n + 1)) (m : Fin (Mi i)) : MvPolynomial (Fin B.card) k :=
    (∏ i' ∈ rest.erase i, cLead i') * cLow i m
  have hrel_G : ∀ i ∈ rest,
      MvPolynomial.aeval yB G_poly * yL i ^ (Mi i) =
        ∑ m : Fin (Mi i), MvPolynomial.aeval yB (dPoly i m) * yL i ^ m.val := by
    intro i hi
    have hG_split : G_poly = (∏ i' ∈ rest.erase i, cLead i') * cLead i := by
      dsimp only [G_poly]; rw [mul_comm, Finset.mul_prod_erase _ _ hi]
    rw [hG_split, map_mul, mul_assoc, hrel_i i hi, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ => by dsimp only [dPoly]; rw [map_mul, mul_assoc]
  let pdegB (P : MvPolynomial (Fin B.card) k) : ℕ := P.support.sup totalDeg
  let M_B : ℕ := 1 + pdegB G_poly +
    rest.sup fun i => Finset.univ.sup fun m : Fin (Mi i) => pdegB (dPoly i m)
  have hG_deg : ∀ β ∈ G_poly.support, totalDeg β ≤ M_B := fun β hβ => by
    have : totalDeg β ≤ pdegB G_poly := Finset.le_sup (f := totalDeg) hβ; omega
  have hd_deg : ∀ i ∈ rest, ∀ (m : Fin (Mi i)) (β : Fin B.card →₀ ℕ),
      β ∈ (dPoly i m).support → totalDeg β ≤ M_B := fun i hi m β hβ => by
    have h1 : totalDeg β ≤ pdegB (dPoly i m) := Finset.le_sup (f := totalDeg) hβ
    have h2 : pdegB (dPoly i m) ≤ Finset.univ.sup fun m' => pdegB (dPoly i m') :=
      Finset.le_sup (f := fun m' => pdegB (dPoly i m')) (Finset.mem_univ m)
    have h3 : (Finset.univ.sup fun m' => pdegB (dPoly i m')) ≤
        rest.sup fun i' => Finset.univ.sup fun m' => pdegB (dPoly i' m') :=
      Finset.le_sup (f := fun i' => Finset.univ.sup fun m' => pdegB (dPoly i' m')) hi
    omega
  let SpanIdx (L_deg : ℕ) :=
    Fin (L_deg + 1) × degLe B.card (L_deg * (M_B + 1)) × ((i : rest) → Fin (Mi i.1))
  let spanEl (L_deg : ℕ) (p : SpanIdx L_deg) : L :=
    xD j₀ ^ p.1.val *
      MvPolynomial.aeval yB (MvPolynomial.monomial p.2.1.1 (1 : k)) *
      ∏ i : rest, yL i.1 ^ (p.2.2 i).val
  have hmon_xD_in : ∀ (L_deg : ℕ) (I : Fin (n + 1) →₀ ℕ), totalDeg I ≤ L_deg →
      (MvPolynomial.aeval yB G_poly) ^ L_deg * ∏ i : Fin (n + 1), xD i ^ (I i) ∈
        Submodule.span k (Set.range (spanEl L_deg)) := fun L_deg I hI =>
    mon_xD_mem_span j₀ B hB_sub eB xD yL hxD_eq hyL_j₀ Mi hMi_pos G_poly M_B dPoly
      hG_deg hd_deg hrel_G L_deg I hI
  have hlift_X : ∀ t : Fin r, ∃ lift : MvPolynomial (Fin (n + 1)) k,
      Ideal.Quotient.mk P₀ lift = ψ (MvPolynomial.X t) :=
    fun t => Ideal.Quotient.mk_surjective (ψ (MvPolynomial.X t))
  choose liftX hliftX using hlift_X
  let K₀ : ℕ := 1 + Finset.univ.sup fun t : Fin r => (liftX t).support.sup totalDeg
  have hhom_L : ∀ q : MvPolynomial (Fin (n + 1)) k,
      ιL (Ideal.Quotient.mk P₀ q) = MvPolynomial.aeval xD q := by
    intro q
    refine MvPolynomial.induction_on (motive := fun q =>
        ιL (Ideal.Quotient.mk P₀ q) = MvPolynomial.aeval xD q)
      q (fun c => ?_) (fun a b ha hb => ?_) (fun a i ha => ?_)
    · rw [MvPolynomial.aeval_C]
      change ιL (Ideal.Quotient.mkₐ k P₀ (MvPolynomial.C c)) = _
      rw [MvPolynomial.C_eq_algebraMap, AlgHom.commutes, AlgHom.commutes]
    · rw [map_add, map_add, map_add, ha, hb]
    · rw [map_mul, map_mul, map_mul, ha, MvPolynomial.aeval_X]
  have hchoose_bound : ∀ D_deg : ℕ,
      (D_deg + r).choose r ≤
        (∏ i : rest, Mi i.1) * ((D_deg + 1) * (K₀ * (M_B + 1)) + 1) ^ (B.card + 1) := by
    intro D_deg
    let L_deg : ℕ := D_deg * K₀
    have hind : LinearIndependent k (fun α : degLe r D_deg =>
        (MvPolynomial.aeval yB G_poly) ^ L_deg *
          ιL (ψ (MvPolynomial.monomial α.1 1))) := by
      rw [Fintype.linearIndependent_iff]
      intro c hc
      have h1 : (MvPolynomial.aeval yB G_poly) ^ L_deg *
          ιL (ψ (∑ α : degLe r D_deg, c α • MvPolynomial.monomial α.1 1)) = 0 := by
        rw [map_sum, map_sum, Finset.mul_sum]
        simpa only [map_smul, Algebra.mul_smul_comm] using hc
      have h2 := (mul_eq_zero.mp h1).resolve_left (pow_ne_zero L_deg hg_ne)
      have hp0 : ∑ α : degLe r D_deg, c α • MvPolynomial.monomial α.1 (1 : k) = 0 :=
        hψ_inj (hιL_inj (by rw [h2, map_zero, map_zero]))
      intro α₀
      have hc0 := congr_arg (MvPolynomial.coeff α₀.1) hp0
      rw [MvPolynomial.coeff_zero, MvPolynomial.coeff_sum, Finset.sum_eq_single α₀] at hc0
      · simpa [MvPolynomial.coeff_smul, MvPolynomial.coeff_monomial] using hc0
      · intro α _ hne
        have hne' : α.1 ≠ α₀.1 := fun heq => hne (Subtype.ext heq)
        simp [MvPolynomial.coeff_smul, MvPolynomial.coeff_monomial, hne']
      · intro hnot; exact absurd (Finset.mem_univ α₀) hnot
    have hspan : ∀ α : degLe r D_deg,
        (MvPolynomial.aeval yB G_poly) ^ L_deg *
          ιL (ψ (MvPolynomial.monomial α.1 1)) ∈
          Submodule.span k (Set.range (spanEl L_deg)) := by
      intro α
      let Q_lift : MvPolynomial (Fin (n + 1)) k := ∏ t : Fin r, liftX t ^ (α.1 t)
      have hQ_mk : ιL (ψ (MvPolynomial.monomial α.1 1)) = MvPolynomial.aeval xD Q_lift := by
        have h1 : ψ (MvPolynomial.monomial α.1 1) = Ideal.Quotient.mk P₀ Q_lift := by
          rw [MvPolynomial.monomial_eq, map_one, one_mul,
            Finsupp.prod_fintype _ _ (fun _ => pow_zero _), map_prod, map_prod]
          refine Finset.prod_congr rfl fun t _ => by rw [map_pow, map_pow, hliftX t]
        rw [h1, hhom_L]
      have hQ_deg : ∀ I ∈ Q_lift.support, totalDeg I ≤ L_deg := by
        have hsupp_mul : ∀ {p₁ p₂ : MvPolynomial (Fin (n + 1)) k} {L₁ L₂ : ℕ},
            (∀ I ∈ p₁.support, totalDeg I ≤ L₁) → (∀ I ∈ p₂.support, totalDeg I ≤ L₂) →
            ∀ I ∈ (p₁ * p₂).support, totalDeg I ≤ L₁ + L₂ := by
          intro p₁ p₂ L₁ L₂ h1 h2 I hI
          have hne := MvPolynomial.mem_support_iff.mp hI
          rw [MvPolynomial.coeff_mul] at hne
          obtain ⟨pr, hpr_m, hpr_ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
          rw [mem_antidiag_iff] at hpr_m
          have hq1 := h1 pr.1 (MvPolynomial.mem_support_iff.mpr (left_ne_zero_of_mul hpr_ne))
          have hq2 := h2 pr.2 (MvPolynomial.mem_support_iff.mpr (right_ne_zero_of_mul hpr_ne))
          have htd : totalDeg pr.1 + totalDeg pr.2 = totalDeg I := by
            rw [← hpr_m]; simp only [totalDeg, Finsupp.add_apply, Finset.sum_add_distrib]
          omega
        have hpow_d : ∀ (t : Fin r) (e : ℕ),
            ∀ I ∈ (liftX t ^ e).support, totalDeg I ≤ e * K₀ := by
          intro t e
          induction e with
          | zero =>
            intro I hI
            have hne := MvPolynomial.mem_support_iff.mp hI
            rw [pow_zero, MvPolynomial.coeff_one] at hne
            have : I = 0 := by by_contra h; exact hne (if_neg (Ne.symm h))
            rw [this, totalDeg_zero]; exact Nat.zero_le _
          | succ e ihe =>
            rw [pow_succ]
            intro I hI
            have hstep := hsupp_mul (L₂ := K₀) ihe (fun J hJ => by
              have h1 : totalDeg J ≤ (liftX t).support.sup totalDeg :=
                Finset.le_sup (f := totalDeg) hJ
              have h2 : (liftX t).support.sup totalDeg ≤
                  Finset.univ.sup fun t' : Fin r => (liftX t').support.sup totalDeg :=
                Finset.le_sup (f := fun t' : Fin r => (liftX t').support.sup totalDeg)
                  (Finset.mem_univ t)
              omega) I hI
            linarith
        have hprod_d : ∀ (u : Finset (Fin r)),
            ∀ I ∈ (∏ t ∈ u, liftX t ^ (α.1 t)).support,
              totalDeg I ≤ (∑ t ∈ u, α.1 t) * K₀ := by
          intro u
          refine Finset.induction_on u ?_ ?_
          · intro I hI
            have hne := MvPolynomial.mem_support_iff.mp hI
            rw [Finset.prod_empty, MvPolynomial.coeff_one] at hne
            have : I = 0 := by by_contra h; exact hne (if_neg (Ne.symm h))
            rw [this, totalDeg_zero]; exact Nat.zero_le _
          · intro t u ht ihu
            rw [Finset.prod_insert ht, Finset.sum_insert ht, add_mul]
            exact hsupp_mul (hpow_d t (α.1 t)) ihu
        intro I hI
        exact (hprod_d Finset.univ I hI).trans
          (Nat.mul_le_mul_right K₀ (mem_degLe_iff.mp α.2))
      rw [hQ_mk, Q_lift.as_sum, map_sum, Finset.mul_sum]
      refine Submodule.sum_mem _ fun I hI => ?_
      rw [MvPolynomial.monomial_eq, map_mul, MvPolynomial.aeval_C, ← Algebra.smul_def,
        Algebra.mul_smul_comm, Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
      refine Submodule.smul_mem _ _ ?_
      have hprod_x :
          MvPolynomial.aeval (R := k) xD
            (∏ i : Fin (n + 1), (MvPolynomial.X i : MvPolynomial (Fin (n + 1)) k) ^ (I i)) =
          ∏ i : Fin (n + 1), xD i ^ (I i) := by
        rw [map_prod]
        exact Finset.prod_congr rfl fun i _ => by simp
      rw [hprod_x]
      exact hmon_xD_in L_deg I (hQ_deg I hI)
    have hcard_le := card_le_of_linearIndependent_in_span hind hspan
    rw [Fintype.card_coe, card_degLe] at hcard_le
    have hspan_card : Fintype.card (SpanIdx L_deg) =
        (L_deg + 1) * (degLe B.card (L_deg * (M_B + 1))).card * (∏ i : rest, Mi i.1) := by
      dsimp only [SpanIdx]
      rw [Fintype.card_prod, Fintype.card_prod, Fintype.card_fin, Fintype.card_coe, Fintype.card_pi]
      simp only [Fintype.card_fin]
      ring
    rw [hspan_card] at hcard_le
    have hbox : (degLe B.card (L_deg * (M_B + 1))).card ≤ (L_deg * (M_B + 1) + 1) ^ B.card := by
      rw [← card_boxDeg]
      exact Finset.card_le_card (Finset.filter_subset _ _)
    have hL1 : L_deg + 1 ≤ (D_deg + 1) * (K₀ * (M_B + 1)) + 1 := by
      dsimp only [L_deg]
      have h1 : D_deg * K₀ ≤ (D_deg + 1) * K₀ := Nat.mul_le_mul_right K₀ (Nat.le_succ D_deg)
      have h2 : (D_deg + 1) * K₀ ≤ (D_deg + 1) * (K₀ * (M_B + 1)) :=
        Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_right K₀ (Nat.succ_pos M_B))
      omega
    have hL2 : L_deg * (M_B + 1) + 1 ≤ (D_deg + 1) * (K₀ * (M_B + 1)) + 1 := by
      dsimp only [L_deg]
      have h1 : D_deg * K₀ * (M_B + 1) = D_deg * (K₀ * (M_B + 1)) := mul_assoc _ _ _
      have h2 : D_deg * (K₀ * (M_B + 1)) ≤ (D_deg + 1) * (K₀ * (M_B + 1)) :=
        Nat.mul_le_mul_right _ (Nat.le_succ D_deg)
      omega
    calc (D_deg + r).choose r
        ≤ (L_deg + 1) * (degLe B.card (L_deg * (M_B + 1))).card * (∏ i : rest, Mi i.1) :=
          hcard_le
      _ = (∏ i : rest, Mi i.1) *
            ((L_deg + 1) * (degLe B.card (L_deg * (M_B + 1))).card) := by ring
      _ ≤ (∏ i : rest, Mi i.1) *
            (((D_deg + 1) * (K₀ * (M_B + 1)) + 1) *
              ((D_deg + 1) * (K₀ * (M_B + 1)) + 1) ^ B.card) :=
          Nat.mul_le_mul_left _
            (Nat.mul_le_mul hL1 (hbox.trans (Nat.pow_le_pow_left hL2 B.card)))
      _ = (∏ i : rest, Mi i.1) *
            ((D_deg + 1) * (K₀ * (M_B + 1)) + 1) ^ (B.card + 1) := by rw [pow_succ']
  exact (le_of_choose_le_poly hchoose_bound).trans (by omega)

/-- Proof of Question 2: for every complete non-archimedean field `K` and
`F ∈ O⟨T_1,...,T_d⟩^{n+1}`,
the projective reduction `red(P(F(O^d) \ {0}))` is contained in a closed algebraic subvariety
of `P^n_k` of affine cone Krull dimension `≤ d + 1`. -/
private theorem proof_question2 : Question2.{u} := by
  classical
  intro K _ _ _ d n F
  let k := ResidueField K
  let S_hom : Set (MvPolynomial (Fin (n + 1)) k) :=
    {H | (∃ t : ℕ, H.IsHomogeneous t) ∧
         ∀ (x : Fin d → unitDiskSubring K) (z : Fin (n + 1) → k),
           IsProjReduction (fun i => tateEval (F i) (fun j => (x j : K))) z →
           MvPolynomial.eval z H = 0}
  let I : Ideal (MvPolynomial (Fin (n + 1)) k) := Ideal.span S_hom
  refine ⟨I, ?_, ?_, ?_⟩
  · -- (1) `I` is a homogeneous ideal
    let J_hom : Ideal (MvPolynomial (Fin (n + 1)) k) :=
      { carrier := {p | ∀ t : ℕ, MvPolynomial.homogeneousComponent t p ∈ I}
        add_mem' := fun {a b} ha hb t => by
          show MvPolynomial.homogeneousComponent t (a + b) ∈ I
          rw [map_add]; exact Ideal.add_mem _ (ha t) (hb t)
        zero_mem' := fun t => by
          show MvPolynomial.homogeneousComponent t 0 ∈ I
          rw [map_zero]; exact I.zero_mem
        smul_mem' := fun c a ha t => by
          show MvPolynomial.homogeneousComponent t (c * a) ∈ I
          rw [homogeneousComponent_mul]
          exact Ideal.sum_mem _ fun i _ => Ideal.mul_mem_left _ _ (ha (t - i)) }
    have hle : I ≤ J_hom := by
      rw [Ideal.span_le]
      rintro H ⟨⟨t₀, hH⟩, hvan⟩ t
      show MvPolynomial.homogeneousComponent t H ∈ I
      by_cases ht : t = t₀
      · subst ht
        have hself : MvPolynomial.homogeneousComponent t H = H := by
          apply MvPolynomial.ext; intro J
          rw [MvPolynomial.coeff_homogeneousComponent]
          by_cases hJ : MvPolynomial.coeff J H = 0
          · simp [hJ]
          · have hH' : (Finsupp.weight fun _ => (1 : ℕ)) J = t := hH hJ
            rw [Finsupp.degree_eq_weight_one, if_pos hH']
        rw [hself]
        exact Ideal.subset_span ⟨⟨t, hH⟩, hvan⟩
      · have hzero : MvPolynomial.homogeneousComponent t H = 0 := by
          apply MvPolynomial.ext; intro J
          rw [MvPolynomial.coeff_homogeneousComponent, MvPolynomial.coeff_zero]
          by_cases hJ : MvPolynomial.coeff J H = 0
          · simp [hJ]
          · have hH' : (Finsupp.weight fun _ => (1 : ℕ)) J = t₀ := hH hJ
            rw [Finsupp.degree_eq_weight_one, if_neg (by rw [hH']; exact Ne.symm ht)]
        rw [hzero]
        exact I.zero_mem
    exact fun p hp t => hle hp t
  · -- (2) `ringKrullDim (k[X_0,...,X_n] ⧸ I) ≤ d + 1`
    change Order.krullDim (PrimeSpectrum (MvPolynomial (Fin (n + 1)) k ⧸ I)) ≤
      ((d + 1 : ℕ) : WithBot ℕ∞)
    rw [Order.krullDim]
    refine iSup_le fun s => ?_
    let P₀ : Ideal (MvPolynomial (Fin (n + 1)) k) := (s 0).asIdeal.comap (Ideal.Quotient.mk I)
    have hP₀_prime : P₀.IsPrime := Ideal.IsPrime.comap (Ideal.Quotient.mk I)
    have hI_le_P₀ : I ≤ P₀ := by
      intro p hp
      show Ideal.Quotient.mk I p ∈ (s 0).asIdeal
      rw [Ideal.Quotient.eq_zero_iff_mem.mpr hp]
      exact (s 0).asIdeal.zero_mem
    let D := MvPolynomial (Fin (n + 1)) k ⧸ P₀
    have _ : P₀.IsPrime := hP₀_prime
    have _ : IsDomain D := Ideal.Quotient.isDomain P₀
    let pushPrime (idx : Fin (s.length + 1)) : PrimeSpectrum D :=
      ⟨Ideal.map (Ideal.Quotient.mk P₀) ((s idx).asIdeal.comap (Ideal.Quotient.mk I)), by
        have hle_P₀ : P₀ ≤ (s idx).asIdeal.comap (Ideal.Quotient.mk I) :=
          Ideal.comap_mono (s.monotone (Fin.zero_le idx))
        have hker : RingHom.ker (Ideal.Quotient.mk P₀) ≤
            (s idx).asIdeal.comap (Ideal.Quotient.mk I) := by
          rwa [Ideal.mk_ker]
        exact Ideal.map_isPrime_of_surjective Ideal.Quotient.mk_surjective hker⟩
    have hpush_strict : StrictMono pushPrime := by
      intro a b hab
      have hlt_s : (s a).asIdeal < (s b).asIdeal := s.strictMono hab
      obtain ⟨y, hyb, hya⟩ := SetLike.exists_of_lt hlt_s
      obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective y
      have hle_map : (pushPrime a).asIdeal ≤ (pushPrime b).asIdeal :=
        Ideal.map_mono (Ideal.comap_mono hlt_s.le)
      refine lt_of_le_of_ne hle_map ?_
      intro heq
      have hp_b : Ideal.Quotient.mk P₀ p ∈ (pushPrime b).asIdeal :=
        Ideal.mem_map_of_mem _ hyb
      rw [← heq] at hp_b
      rw [Ideal.mem_map_iff_of_surjective _ Ideal.Quotient.mk_surjective] at hp_b
      obtain ⟨p', hp'a, hp'eq⟩ := hp_b
      have hdiff : p - p' ∈ P₀ := Ideal.Quotient.eq.mp hp'eq.symm
      have hdiff_a : p - p' ∈ (s a).asIdeal.comap (Ideal.Quotient.mk I) :=
        Ideal.comap_mono (s.monotone (Fin.zero_le a)) hdiff
      have hp_a : p ∈ (s a).asIdeal.comap (Ideal.Quotient.mk I) := by
        have : p = (p - p') + p' := by ring
        rw [this]; exact Ideal.add_mem _ hdiff_a hp'a
      exact hya hp_a
    let sD : LTSeries (PrimeSpectrum D) :=
      { length := s.length
        toFun := pushPrime
        step := fun _ => hpush_strict Fin.castSucc_lt_succ }
    have hs_le_D : (s.length : WithBot ℕ∞) ≤ ringKrullDim D :=
      le_iSup (fun l : LTSeries (PrimeSpectrum D) => (l.length : WithBot ℕ∞)) sD
    obtain ⟨r, ψ, _, hψ_inj, q, gen, hgen⟩ :=
      poly_noether_normalization (Ideal.Quotient.mkₐ k P₀) Ideal.Quotient.mk_surjective
    have hD_le_r : ringKrullDim D ≤ (r : WithBot ℕ∞) :=
      ringKrullDim_le_of_finite_inj ψ gen hgen
    have hr_le : r ≤ d + 1 := by
      by_cases hall_X : ∀ j : Fin (n + 1), MvPolynomial.X j ∈ P₀
      · -- Case 1: all `X j ∈ P₀`, so `D` is 1-dimensional over `k` and `r = 0`
        have hD_span1 : ∀ x : D, x ∈ Submodule.span k (Set.range (fun _ : Fin 1 => (1 : D))) := by
          intro x
          obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective x
          have hsub : p - MvPolynomial.C (MvPolynomial.coeff 0 p) ∈ P₀ := by
            have h1 : p - MvPolynomial.C (MvPolynomial.coeff 0 p) =
                ∑ J ∈ p.support.erase 0, MvPolynomial.monomial J (MvPolynomial.coeff J p) := by
              nth_rw 1 [p.as_sum]
              by_cases h0 : (0 : Fin (n + 1) →₀ ℕ) ∈ p.support
              · rw [← Finset.add_sum_erase _ _ h0, MvPolynomial.monomial_zero']; abel
              · rw [MvPolynomial.notMem_support_iff.mp h0, map_zero, sub_zero,
                  Finset.erase_eq_of_notMem h0]
            rw [h1]
            refine Ideal.sum_mem _ fun J hJ => ?_
            have hJ_ne : J ≠ 0 := (Finset.mem_erase.mp hJ).1
            have hex_j : ∃ j : Fin (n + 1), 0 < J j := by
              by_contra h; push Not at h
              exact hJ_ne (by ext j; rw [Finsupp.zero_apply]; exact Nat.eq_zero_of_le_zero (h j))
            obtain ⟨j, hj⟩ := hex_j
            have hdiv : MvPolynomial.monomial J (MvPolynomial.coeff J p) =
                MvPolynomial.monomial (J - Finsupp.single j 1) (MvPolynomial.coeff J p) *
                  MvPolynomial.X j := by
              rw [MvPolynomial.X, MvPolynomial.monomial_mul, mul_one]
              refine congr_arg (fun s => MvPolynomial.monomial s (MvPolynomial.coeff J p)) ?_
              ext i
              simp only [Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_apply]
              split_ifs with hi
              · subst hi; omega
              · omega
            rw [hdiv]
            exact Ideal.mul_mem_left _ _ (hall_X j)
          have hmk : Ideal.Quotient.mk P₀ p = MvPolynomial.coeff 0 p • (1 : D) := by
            have h0 : Ideal.Quotient.mk P₀ (p - MvPolynomial.C (MvPolynomial.coeff 0 p)) = 0 :=
              Ideal.Quotient.eq_zero_iff_mem.mpr hsub
            rw [map_sub, sub_eq_zero] at h0
            rw [h0]
            change Ideal.Quotient.mkₐ k P₀ (MvPolynomial.C (MvPolynomial.coeff 0 p)) = _
            rw [MvPolynomial.C_eq_algebraMap, AlgHom.commutes, Algebra.smul_def, mul_one]
          rw [hmk]
          exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩)
        by_contra hgt
        have hr1 : 0 < r := by omega
        let idx0 : Fin r := ⟨0, hr1⟩
        have hind2 : LinearIndependent k (fun m : Fin 2 => ψ (MvPolynomial.X idx0 ^ m.val)) := by
          rw [Fintype.linearIndependent_iff]
          intro c hc
          have hsum0 : ψ (∑ m : Fin 2, c m • MvPolynomial.X idx0 ^ m.val) = 0 := by
            rw [map_sum]; simpa only [map_smul] using hc
          have hp0 : ∑ m : Fin 2, c m • MvPolynomial.X idx0 ^ m.val =
              (0 : MvPolynomial (Fin r) k) := hψ_inj (by rw [hsum0, map_zero])
          intro m
          have hcm := congr_arg (MvPolynomial.coeff (Finsupp.single idx0 m.val)) hp0
          rw [MvPolynomial.coeff_zero, MvPolynomial.coeff_sum, Finset.sum_eq_single m] at hcm
          · have hXp : MvPolynomial.X idx0 ^ m.val =
                MvPolynomial.monomial (Finsupp.single idx0 m.val) (1 : k) := by
              rw [MvPolynomial.monomial_eq, map_one, one_mul,
                Finsupp.prod_single_index (h := fun n e => MvPolynomial.X n ^ e) (pow_zero _)]
            simpa [hXp, MvPolynomial.coeff_smul, MvPolynomial.coeff_monomial] using hcm
          · intro m' _ hm'
            have hXp : MvPolynomial.X idx0 ^ m'.val =
                MvPolynomial.monomial (Finsupp.single idx0 m'.val) (1 : k) := by
              rw [MvPolynomial.monomial_eq, map_one, one_mul,
                Finsupp.prod_single_index (h := fun n e => MvPolynomial.X n ^ e) (pow_zero _)]
            have hne_s : Finsupp.single idx0 m'.val ≠ Finsupp.single idx0 m.val := by
              intro h; apply hm'; apply Fin.ext
              simpa using congr_arg (fun a : Fin r →₀ ℕ => a idx0) h
            simp [hXp, MvPolynomial.coeff_smul, MvPolynomial.coeff_monomial, hne_s]
          · intro hnot; exact absurd (Finset.mem_univ m) hnot
        have h2le1 := card_le_of_linearIndependent_in_span hind2 (fun _ => hD_span1 _)
        rw [Fintype.card_fin, Fintype.card_fin] at h2le1
        omega
      · -- Case 2: `∃ j₀, X j₀ ∉ P₀`, use `single_poly_lemma` + `trdeg_bound_of_dep_d1`
        push Not at hall_X
        obtain ⟨j₀, hj₀⟩ := hall_X
        refine trdeg_bound_of_dep_d1 P₀ j₀ hj₀ ψ hψ_inj ?_
        dsimp only
        intro σ _
        let L := FractionRing D
        let ιL : D →ₐ[k] L := IsScalarTower.toAlgHom k D L
        have hιL_inj : Function.Injective ιL := IsFractionRing.injective D L
        let xD (i : Fin (n + 1)) : L := ιL (Ideal.Quotient.mk P₀ (MvPolynomial.X i))
        have hxj₀_ne : xD j₀ ≠ 0 := by
          intro h0
          have h1 : Ideal.Quotient.mk P₀ (MvPolynomial.X j₀) = 0 :=
            hιL_inj (by change xD j₀ = ιL 0; rw [h0, map_zero])
          exact hj₀ (Ideal.Quotient.eq_zero_iff_mem.mp h1)
        let yL (i : Fin (n + 1)) : L := xD i / xD j₀
        have hxD_eq : ∀ i : Fin (n + 1), xD i = xD j₀ * yL i := fun i => by
          dsimp only [yL]; rw [mul_div_cancel₀ _ hxj₀_ne]
        let G : Fin (d + 2) → TateAlgebraO K d := Fin.cases (F j₀) (fun t => F (σ t))
        obtain ⟨P, hP_ne, hP_van⟩ := single_poly_lemma G
        let DP : ℕ := P.support.sup totalDeg
        let H : MvPolynomial (Fin (n + 1)) k :=
          ∑ α ∈ P.support, MvPolynomial.C (MvPolynomial.coeff α P) *
            (∏ t : Fin (d + 1), MvPolynomial.X (σ t) ^ (α t)) *
            MvPolynomial.X j₀ ^ (DP - totalDeg α)
        have hH_hom : H.IsHomogeneous DP := by
          refine MvPolynomial.IsHomogeneous.sum _ _ _ fun α hα => ?_
          have hle_DP : totalDeg α ≤ DP := Finset.le_sup (f := totalDeg) hα
          have hprod_hom : (∏ t : Fin (d + 1),
              MvPolynomial.X (σ t) ^ (α t) : MvPolynomial (Fin (n + 1)) k).IsHomogeneous
              (totalDeg α) := by
            have hstep : ∀ u : Finset (Fin (d + 1)),
                (∏ t ∈ u, (MvPolynomial.X (σ t) : MvPolynomial (Fin (n + 1)) k) ^
                  (α t)).IsHomogeneous (∑ t ∈ u, α t) := by
              intro u
              refine Finset.induction_on u
                (by simpa using MvPolynomial.isHomogeneous_one (Fin (n + 1)) k) ?_
              intro t u' ht ihu
              rw [Finset.prod_insert ht, Finset.sum_insert ht]
              simpa only [one_mul] using
                ((MvPolynomial.isHomogeneous_X k (σ t)).pow (α t)).mul ihu
            simpa [totalDeg] using hstep Finset.univ
          have h1 := (MvPolynomial.isHomogeneous_C (Fin (n + 1)) (MvPolynomial.coeff α P)).mul
            hprod_hom
          rw [zero_add] at h1
          have h2 := h1.mul ((MvPolynomial.isHomogeneous_X k j₀).pow (DP - totalDeg α))
          rwa [one_mul, Nat.add_sub_of_le hle_DP] at h2
        have hXjH_mem : MvPolynomial.X j₀ * H ∈ S_hom := by
          refine ⟨⟨1 + DP, (MvPolynomial.isHomogeneous_X k j₀).mul hH_hom⟩, ?_⟩
          intro x z hproj
          rw [map_mul, MvPolynomial.eval_X]
          by_cases hzj0 : z j₀ = 0
          · rw [hzj0, zero_mul]
          · obtain ⟨c, u, hc_ne, hu_eq, _, hz_eq⟩ := hproj
            have huj0_norm : ‖(u j₀ : K)‖ = 1 := by
              have hnot_lt : ¬ ‖(u j₀ : K)‖ < 1 := fun hlt =>
                hzj0 (by rw [hz_eq j₀]; exact (residueMk_eq_zero_iff _).mpr hlt)
              exact le_antisymm (u j₀).2 (not_lt.mp hnot_lt)
            have hG0_pos : 0 < ‖tateEval (G 0) (fun j => (x j : K))‖ := by
              change 0 < ‖tateEval (F j₀) (fun j => (x j : K))‖
              have h1 : ‖c‖ * ‖tateEval (F j₀) (fun j => (x j : K))‖ = 1 := by
                rw [← norm_mul, ← hu_eq j₀, huj0_norm]
              by_contra hle0
              have h0 : ‖tateEval (F j₀) (fun j => (x j : K))‖ = 0 :=
                le_antisymm (not_lt.mp hle0) (norm_nonneg _)
              rw [h0, mul_zero] at h1; norm_num at h1
            have hG_le : ∀ t : Fin (d + 1),
                ‖tateEval (G t.succ) (fun j => (x j : K))‖ ≤
                  ‖tateEval (G 0) (fun j => (x j : K))‖ := by
              intro t
              change ‖tateEval (F (σ t)) (fun j => (x j : K))‖ ≤
                ‖tateEval (F j₀) (fun j => (x j : K))‖
              have hc_pos : 0 < ‖c‖ := norm_pos_iff.mpr hc_ne
              have hmul_le : ‖c‖ * ‖tateEval (F (σ t)) (fun j => (x j : K))‖ ≤
                  ‖c‖ * ‖tateEval (F j₀) (fun j => (x j : K))‖ := by
                rw [← norm_mul, ← norm_mul, ← hu_eq (σ t), ← hu_eq j₀, huj0_norm]
                exact (u (σ t)).2
              exact le_of_mul_le_mul_left hmul_le hc_pos
            have hP0 := hP_van x hG0_pos hG_le
            have hratio : ∀ t : Fin (d + 1),
                residueMk K ⟨tateEval (G t.succ) (fun j => (x j : K)) /
                  tateEval (G 0) (fun j => (x j : K)), by
                    show ‖tateEval (G t.succ) _ / tateEval (G 0) _‖ ≤ 1
                    rw [norm_div]; exact (div_le_one hG0_pos).mpr (hG_le t)⟩ =
                z (σ t) / z j₀ := by
              intro t
              have hdiv_eq : tateEval (G t.succ) (fun j => (x j : K)) /
                  tateEval (G 0) (fun j => (x j : K)) = (u (σ t) : K) / (u j₀ : K) := by
                change tateEval (F (σ t)) _ / tateEval (F j₀) _ = _
                rw [hu_eq (σ t), hu_eq j₀, mul_div_mul_left _ _ hc_ne]
              have hmul : (⟨tateEval (G t.succ) (fun j => (x j : K)) /
                  tateEval (G 0) (fun j => (x j : K)), by
                    show ‖tateEval (G t.succ) _ / tateEval (G 0) _‖ ≤ 1
                    rw [norm_div]; exact (div_le_one hG0_pos).mpr (hG_le t)⟩ :
                  unitDiskSubring K) * u j₀ = u (σ t) := by
                apply Subtype.ext
                change (tateEval (G t.succ) _ / tateEval (G 0) _) * (u j₀ : K) = (u (σ t) : K)
                rw [hdiv_eq, div_mul_cancel₀ _ (by
                  intro h0; rw [h0, norm_zero] at huj0_norm; norm_num at huj0_norm)]
              have hrm := congr_arg (residueMk K) hmul
              rw [map_mul, ← hz_eq j₀, ← hz_eq (σ t)] at hrm
              exact eq_div_of_mul_eq hzj0 hrm
            have hH_eval : MvPolynomial.eval z H =
                z j₀ ^ DP * MvPolynomial.eval (fun t => z (σ t) / z j₀) P := by
              dsimp only [H]
              rw [map_sum]
              conv_rhs => rw [P.as_sum]
              rw [map_sum]
              rw [show z j₀ ^ DP * ∑ x ∈ P.support,
                  MvPolynomial.eval (fun t => z (σ t) / z j₀)
                    (MvPolynomial.monomial x (MvPolynomial.coeff x P)) =
                  ∑ x ∈ P.support, z j₀ ^ DP *
                    MvPolynomial.eval (fun t => z (σ t) / z j₀)
                      (MvPolynomial.monomial x (MvPolynomial.coeff x P)) from
                Finset.mul_sum _ _ _]
              refine Finset.sum_congr rfl fun α hα => ?_
              have hle_DP : totalDeg α ≤ DP := Finset.le_sup (f := totalDeg) hα
              rw [map_mul, map_mul, map_prod, map_pow, MvPolynomial.eval_C, MvPolynomial.eval_X,
                MvPolynomial.eval_monomial]
              have hprod_div : ∏ t : Fin (d + 1), (z (σ t) / z j₀) ^ (α t) =
                  (∏ t : Fin (d + 1), z (σ t) ^ (α t)) / z j₀ ^ totalDeg α := by
                simp_rw [div_pow, Finset.prod_div_distrib, Finset.prod_pow_eq_pow_sum]; rfl
              rw [Finsupp.prod_fintype _ _ (fun _ => pow_zero _), hprod_div]
              have hpow_z : z j₀ ^ DP = z j₀ ^ (DP - totalDeg α) * z j₀ ^ totalDeg α := by
                rw [← pow_add, Nat.sub_add_cancel hle_DP]
              have hzj_pow : z j₀ ^ totalDeg α ≠ 0 := pow_ne_zero _ hzj0
              calc MvPolynomial.coeff α P *
                    (∏ t : Fin (d + 1), MvPolynomial.eval z (MvPolynomial.X (σ t) ^ (α t))) *
                    z j₀ ^ (DP - totalDeg α)
                  = MvPolynomial.coeff α P *
                    (∏ t : Fin (d + 1), z (σ t) ^ (α t)) * z j₀ ^ (DP - totalDeg α) := by
                      congr 2; refine Finset.prod_congr rfl fun t _ => by simp
                _ = z j₀ ^ DP * (MvPolynomial.coeff α P *
                    ((∏ t : Fin (d + 1), z (σ t) ^ (α t)) / z j₀ ^ totalDeg α)) := by
                      rw [hpow_z]; field_simp [hzj_pow]
            have hP_z : MvPolynomial.eval (fun t => z (σ t) / z j₀) P = 0 := by
              have : (fun t => z (σ t) / z j₀) = fun t =>
                  residueMk K ⟨tateEval (G t.succ) (fun j => (x j : K)) /
                    tateEval (G 0) (fun j => (x j : K)), by
                      show ‖tateEval (G t.succ) _ / tateEval (G 0) _‖ ≤ 1
                      rw [norm_div]; exact (div_le_one hG0_pos).mpr (hG_le t)⟩ :=
                funext fun t => (hratio t).symm
              rw [this]; exact hP0
            rw [hH_eval, hP_z, mul_zero, mul_zero]
        have hH_P₀ : H ∈ P₀ :=
          (hP₀_prime.mem_or_mem (hI_le_P₀ (Ideal.subset_span hXjH_mem))).resolve_left hj₀
        refine ⟨P, hP_ne, ?_⟩
        have hH_L : ιL (Ideal.Quotient.mk P₀ H) = 0 := by
          rw [Ideal.Quotient.eq_zero_iff_mem.mpr hH_P₀, map_zero]
        have hhom : ∀ q : MvPolynomial (Fin (n + 1)) k,
            ιL (Ideal.Quotient.mk P₀ q) = MvPolynomial.aeval xD q := by
          intro q
          refine MvPolynomial.induction_on (motive := fun q =>
              ιL (Ideal.Quotient.mk P₀ q) = MvPolynomial.aeval xD q)
            q (fun c => ?_) (fun a b ha hb => ?_) (fun a i ha => ?_)
          · rw [MvPolynomial.aeval_C]
            change ιL (Ideal.Quotient.mkₐ k P₀ (MvPolynomial.C c)) = _
            rw [MvPolynomial.C_eq_algebraMap, AlgHom.commutes, AlgHom.commutes]
          · rw [map_add, map_add, map_add, ha, hb]
          · rw [map_mul, map_mul, map_mul, ha, MvPolynomial.aeval_X]
        have hH_calc : ιL (Ideal.Quotient.mk P₀ H) =
            xD j₀ ^ DP * MvPolynomial.aeval (fun t => yL (σ t)) P := by
          rw [hhom H]
          dsimp only [H]
          rw [map_sum]
          conv_rhs => rw [P.as_sum]
          rw [map_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun α hα => ?_
          have hle_DP : totalDeg α ≤ DP := Finset.le_sup (f := totalDeg) hα
          rw [map_mul, map_mul, map_prod, map_pow, MvPolynomial.aeval_C, MvPolynomial.aeval_X,
            MvPolynomial.monomial_eq, map_mul, MvPolynomial.aeval_C,
            Finsupp.prod_fintype _ _ (fun _ => pow_zero _), map_prod]
          have hprod_x : ∏ t : Fin (d + 1),
              MvPolynomial.aeval (R := k) xD
                ((MvPolynomial.X (σ t) : MvPolynomial (Fin (n + 1)) k) ^ α t) =
              xD j₀ ^ totalDeg α *
                ∏ t : Fin (d + 1),
                  MvPolynomial.aeval (R := k) (fun t => yL (σ t))
                    ((MvPolynomial.X t : MvPolynomial (Fin (d + 1)) k) ^ α t) := by
            have h1 : ∀ t : Fin (d + 1),
                MvPolynomial.aeval (R := k) xD
                  ((MvPolynomial.X (σ t) : MvPolynomial (Fin (n + 1)) k) ^ α t) =
                  xD j₀ ^ (α t) *
                    MvPolynomial.aeval (R := k) (fun t => yL (σ t))
                      ((MvPolynomial.X t : MvPolynomial (Fin (d + 1)) k) ^ α t) := fun t => by
              rw [map_pow, map_pow, MvPolynomial.aeval_X, MvPolynomial.aeval_X, hxD_eq (σ t),
                mul_pow]
            rw [Finset.prod_congr rfl (fun t _ => h1 t), Finset.prod_mul_distrib,
              Finset.prod_pow_eq_pow_sum]; rfl
          rw [hprod_x]
          have hpow_x : xD j₀ ^ DP = xD j₀ ^ (DP - totalDeg α) * xD j₀ ^ totalDeg α := by
            rw [← pow_add, Nat.sub_add_cancel hle_DP]
          rw [hpow_x]; ring
        rw [hH_calc] at hH_L
        exact (mul_eq_zero.mp hH_L).resolve_left (pow_ne_zero DP hxj₀_ne)
    have hr_cast : (r : WithBot ℕ∞) ≤ ((d + 1 : ℕ) : WithBot ℕ∞) := by
      exact_mod_cast hr_le
    exact hs_le_D.trans (hD_le_r.trans hr_cast)
  · -- (3) Every `p ∈ I` vanishes on every projective reduction `z`
    intro x z hproj p hp
    let J_van : Ideal (MvPolynomial (Fin (n + 1)) k) :=
      { carrier := {q | MvPolynomial.eval z q = 0}
        add_mem' := fun {a b} ha hb => by
          show MvPolynomial.eval z (a + b) = 0; rw [map_add, ha, hb, add_zero]
        zero_mem' := by show MvPolynomial.eval z 0 = 0; exact map_zero _
        smul_mem' := fun c a ha => by
          show MvPolynomial.eval z (c * a) = 0; rw [map_mul, ha, mul_zero] }
    have hle : I ≤ J_van := by
      rw [Ideal.span_le]
      rintro H ⟨_, hvan⟩
      exact hvan x z hproj
    exact hle hp

end ProofQ2

end MO466018Proof

theorem OMA.solution : type_of% @OMA.S_mo_466018.main :=
  ⟨MO466018Proof.disproof_question1, MO466018Proof.proof_question2⟩
