import OMAStatements.S_mo_233960

open MeasureTheory
namespace OMA.S_mo_233960

def B_cell {d : ℕ} (e : Equiv.Perm (Fin d)) : Set (Point d) :=
  {x | (∀ i, 0 ≤ x i ∧ x i ≤ 1) ∧ ∀ i j, e i ≤ e j → x i ≤ x j}

def B_diag (d : ℕ) : Set (Point d) := {x | ∃ i j, i ≠ j ∧ x i = x j}

lemma B_diag_null (d : ℕ) : volume (B_diag d) = 0 := by
  have hD : B_diag d = ⋃ i, ⋃ j, ⋃ (_ : i ≠ j), {x : Point d | x i = x j} := by
    ext x; simp [B_diag]
  rw [hD]
  refine measure_iUnion_null fun i => measure_iUnion_null fun j =>
    measure_iUnion_null fun hij => ?_
  let L : Point d →ₗ[ℝ] ℝ :=
    (LinearMap.proj (R := ℝ) (φ := fun _ : Fin d => ℝ) i) - LinearMap.proj (R := ℝ) j
  have hs : (LinearMap.ker L : Set (Point d)) = {x | x i = x j} := by
    ext x; simp [L, sub_eq_zero]
  rw [← hs]
  apply Measure.addHaar_submodule
  intro h
  have hmem : (Pi.single i (1:ℝ) : Point d) ∈ LinearMap.ker L := by rw [h]; trivial
  simp [L, Ne.symm hij] at hmem

lemma B_cell_closed {d : ℕ} (e : Equiv.Perm (Fin d)) : IsClosed (B_cell e) := by
  have hc : B_cell e = (⋂ i, ({x : Point d | 0 ≤ x i} ∩ {x | x i ≤ 1})) ∩
      ⋂ i, ⋂ j, ⋂ (_ : e i ≤ e j), {x : Point d | x i ≤ x j} := by
    ext x; simp [B_cell]
  rw [hc]
  refine IsClosed.inter (isClosed_iInter fun i => IsClosed.inter ?_ ?_)
    (isClosed_iInter fun i => isClosed_iInter fun j => isClosed_iInter fun _ => ?_)
  · exact isClosed_le continuous_const (continuous_apply i)
  · exact isClosed_le (continuous_apply i) continuous_const
  · exact isClosed_le (continuous_apply i) (continuous_apply j)

lemma B_mem_cell_sort {d : ℕ} (x : Point d) (hx : ∀ i, 0 ≤ x i ∧ x i ≤ 1) :
    x ∈ B_cell (Tuple.sort x).symm := by
  refine ⟨hx, fun i j hij => ?_⟩
  have := Tuple.monotone_sort x hij
  simpa using this

lemma B_cell_unique {d : ℕ} {x : Point d} (hx : Function.Injective x)
    {e : Equiv.Perm (Fin d)} (he : x ∈ B_cell e) : e = (Tuple.sort x).symm := by
  have h : e.symm = Tuple.sort x := by
    rw [Tuple.eq_sort_iff]
    refine ⟨fun k l hkl => he.2 (e.symm k) (e.symm l) (by simpa using hkl),
      fun i j hij hfij => ?_⟩
    exact absurd (e.symm.injective (hx hfij)) hij.ne
  rw [← h, Equiv.symm_symm]

lemma B_inj_of_not_diag {d : ℕ} {x : Point d} (hx : x ∉ B_diag d) : Function.Injective x := by
  intro i j h
  by_contra hne
  exact hx ⟨i, j, hne, h⟩

lemma B_cell_inter {d : ℕ} {e e' : Equiv.Perm (Fin d)} (hne : e ≠ e') :
    B_cell e ∩ B_cell e' ⊆ B_diag d := by
  rintro x ⟨h1, h2⟩
  by_contra hx
  have inj := B_inj_of_not_diag hx
  exact hne ((B_cell_unique inj h1).trans (B_cell_unique inj h2).symm)

lemma B_cell_vol {d : ℕ} (e : Equiv.Perm (Fin d)) :
    volume (B_cell e) = volume (B_cell (1 : Equiv.Perm (Fin d))) := by
  have hp := volume_measurePreserving_piCongrLeft (fun _ : Fin d => ℝ) e
  have hpre : B_cell e = (MeasurableEquiv.piCongrLeft (fun _ : Fin d => ℝ) e) ⁻¹'
      B_cell (1 : Equiv.Perm (Fin d)) := by
    have key : ∀ x : Point d, ∀ a, MeasurableEquiv.piCongrLeft (fun _ : Fin d => ℝ) e x a
        = x (e.symm a) := by
      intro x a
      rw [MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply]
      simp
    ext x
    simp only [B_cell, Set.mem_ofPred_eq, Set.mem_preimage, key, Equiv.Perm.one_apply]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨fun i => h1 _, fun i j hij => h2 _ _ (by simpa using hij)⟩
    · rintro ⟨h1, h2⟩
      refine ⟨fun i => by simpa using h1 (e i), fun i j hij => ?_⟩
      simpa using h2 (e i) (e j) hij
  rw [hpre]
  exact hp.measure_preimage_equiv _

lemma B_main {d : ℕ} (r : Fin d → Fin d → Prop) :
    volume (orderRegion r) =
      (linearExtensions r : ENNReal) * volume (B_cell (1 : Equiv.Perm (Fin d))) := by
  classical
  set S := Finset.univ.filter (fun e : Equiv.Perm (Fin d) => ∀ i j, r i j → e i ≤ e j) with hS
  have hLE : linearExtensions r = S.card := rfl
  have hU : volume (⋃ e ∈ S, B_cell e) = ∑ e ∈ S, volume (B_cell e) := by
    refine measure_biUnion_finset₀ ?_ ?_
    · intro e _ e' _ hne
      exact measure_mono_null (B_cell_inter hne) (B_diag_null d)
    · intro e _
      exact (B_cell_closed e).measurableSet.nullMeasurableSet
  have hsub1 : (⋃ e ∈ S, B_cell e) ⊆ orderRegion r := by
    intro x hx
    simp only [Set.mem_iUnion] at hx
    obtain ⟨e, he, hxe⟩ := hx
    have he' := (Finset.mem_filter.1 he).2
    exact ⟨hxe.1, fun i j hij => hxe.2 i j (he' i j hij)⟩
  have hsub2 : orderRegion r ⊆ (⋃ e ∈ S, B_cell e) ∪ B_diag d := by
    intro x hx
    by_cases hD : x ∈ B_diag d
    · exact Or.inr hD
    left
    have inj := B_inj_of_not_diag hD
    have hc := B_mem_cell_sort x hx.1
    simp only [Set.mem_iUnion]
    refine ⟨(Tuple.sort x).symm, Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩, hc⟩
    intro i j hij
    by_contra hle
    have hlt := not_le.mp hle
    have h1 := hc.2 j i hlt.le
    have h2 := hx.2 i j hij
    have hij' : i = j := inj (le_antisymm h2 h1)
    subst hij'
    exact lt_irrefl _ hlt
  have hvol : volume (orderRegion r) = volume (⋃ e ∈ S, B_cell e) := by
    refine le_antisymm ?_ (measure_mono hsub1)
    calc volume (orderRegion r) ≤ volume ((⋃ e ∈ S, B_cell e) ∪ B_diag d) := measure_mono hsub2
      _ ≤ volume (⋃ e ∈ S, B_cell e) + volume (B_diag d) := measure_union_le _ _
      _ = volume (⋃ e ∈ S, B_cell e) := by rw [B_diag_null, add_zero]
  rw [hvol, hU, hLE]
  simp only [B_cell_vol, Finset.sum_const, nsmul_eq_mul]

lemma B_cube_vol (d : ℕ) : volume (orderRegion (fun _ _ : Fin d => False)) = 1 := by
  have h : orderRegion (fun _ _ : Fin d => False) = Set.Icc (0 : Point d) 1 := by
    ext x
    simp [orderRegion, Set.mem_Icc, Pi.le_def, forall_and]
  rw [h, Real.volume_Icc_pi]
  simp

lemma B_cube_LE (d : ℕ) : linearExtensions (fun _ _ : Fin d => False) = d.factorial := by
  classical
  unfold linearExtensions
  simp [Fintype.card_perm]

lemma B_cell_one_vol (d : ℕ) :
    (d.factorial : ENNReal) * volume (B_cell (1 : Equiv.Perm (Fin d))) = 1 := by
  have h := B_main (fun _ _ : Fin d => False)
  rw [B_cube_vol, B_cube_LE] at h
  exact h.symm

theorem B_orderRegion_volume (d : ℕ) (r : Fin d → Fin d → Prop) :
    (volume (orderRegion r)).toReal * (d.factorial : ℝ) = (linearExtensions r : ℝ) := by
  have h1 := congrArg ENNReal.toReal (B_cell_one_vol d)
  rw [ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_one] at h1
  rw [B_main, ENNReal.toReal_mul, ENNReal.toReal_natCast, mul_assoc, mul_comm _ (d.factorial : ℝ),
    h1, mul_one]

theorem B_volume_monotone_cube (d : ℕ) :
    volume {x : Point d | (∀ i, 0 ≤ x i ∧ x i ≤ 1) ∧ ∀ i j, i ≤ j → x i ≤ x j}
      = ENNReal.ofReal (1 / (d.factorial : ℝ)) := by
  have hset : {x : Point d | (∀ i, 0 ≤ x i ∧ x i ≤ 1) ∧ ∀ i j, i ≤ j → x i ≤ x j}
      = B_cell (1 : Equiv.Perm (Fin d)) := by
    ext x
    simp [B_cell]
  rw [hset]
  have h := B_cell_one_vol d
  have hpos : (0 : ℝ) < d.factorial := by exact_mod_cast Nat.factorial_pos d
  rw [ENNReal.ofReal_div_of_pos hpos, ENNReal.ofReal_one, ENNReal.ofReal_natCast]
  rw [ENNReal.eq_div_iff (by simp [Nat.factorial_ne_zero]) (by simp)]
  exact h

end OMA.S_mo_233960

open MeasureTheory
namespace OMA.S_mo_233960


theorem V_hull_eq {d : ℕ} (v : Vertices d) :
    simplex v = (fun μ : Fin (d + 1) → ℝ => ∑ l, μ l • v l) '' stdSimplex ℝ (Fin (d + 1)) := by
  classical
  have h1 : (fun μ : Fin (d + 1) → ℝ => ∑ l, μ l • v l) =
      (Fintype.linearCombination ℝ v : (Fin (d + 1) → ℝ) → Point d) := by
    funext μ
    rw [Fintype.linearCombination_apply]
  rw [h1, ← convexHull_basis_eq_stdSimplex, LinearMap.image_convexHull, ← Set.range_comp]
  unfold simplex
  congr 2
  funext i
  simp [Fintype.linearCombination_apply]

noncomputable def V_N (d : ℕ) : Matrix (Fin d) (Fin d) ℝ := fun i k => if k ≤ i then 1 else 0

theorem V_N_apply {d : ℕ} (y : Point d) (i : Fin d) :
    (Matrix.toLin' (V_N d) y) i = ∑ k ∈ Finset.univ.filter (fun k => k ≤ i), y k := by
  simp [Matrix.toLin'_apply, Matrix.mulVec, dotProduct, V_N, Finset.sum_filter]

theorem V_N_det (d : ℕ) : (V_N d).det = 1 := by
  rw [Matrix.det_of_isLowerTriangular]
  · simp [V_N]
  · intro i j hij
    have : ¬ j ≤ i := by
      have := hij
      simp only [OrderDual.toDual_lt_toDual] at this
      exact not_le.mpr this
    simp [V_N, this]

theorem V_filter_succ {d : ℕ} (y : Point d) (i j : Fin d) (h : i.val = j.val + 1) :
    ∑ k ∈ Finset.univ.filter (fun k => k ≤ i), y k
      = (∑ k ∈ Finset.univ.filter (fun k => k ≤ j), y k) + y i := by
  have e : Finset.univ.filter (fun k => k ≤ i) = insert i (Finset.univ.filter (fun k => k ≤ j)) := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Fin.le_iff_val_le_val, Fin.ext_iff]
    omega
  rw [e, Finset.sum_insert, add_comm]
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.le_iff_val_le_val]
  omega

theorem V_filter_zero {d : ℕ} (y : Point d) (i : Fin d) (h : i.val = 0) :
    ∑ k ∈ Finset.univ.filter (fun k => k ≤ i), y k = y i := by
  have e : Finset.univ.filter (fun k => k ≤ i) = {i} := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
      Fin.le_iff_val_le_val, Fin.ext_iff]
    omega
  rw [e, Finset.sum_singleton]

theorem V_S0_eq (d : ℕ) :
    {y : Point d | (∀ i, 0 ≤ y i) ∧ ∑ i, y i ≤ 1} =
      Matrix.toLin' (V_N d) ⁻¹'
        {x : Point d | (∀ i, 0 ≤ x i ∧ x i ≤ 1) ∧ ∀ i j, i ≤ j → x i ≤ x j} := by
  ext y
  simp only [Set.mem_ofPred_eq, Set.mem_preimage, V_N_apply]
  constructor
  · rintro ⟨h0, h1⟩
    refine ⟨fun i => ⟨Finset.sum_nonneg (fun k _ => h0 k), ?_⟩, fun i j hij => ?_⟩
    · refine le_trans ?_ h1
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun k _ _ => h0 k)
    · refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun k _ _ => h0 k)
      intro k
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      intro hk
      exact le_trans hk hij
  · rintro ⟨hb, hm⟩
    have h0 : ∀ i, 0 ≤ y i := by
      intro i
      rcases Nat.eq_zero_or_pos i.val with hi | hi
      · rw [← V_filter_zero y i hi]
        exact (hb i).1
      · let j : Fin d := ⟨i.val - 1, by omega⟩
        have hji : j ≤ i := by
          rw [Fin.le_iff_val_le_val]
          simp only [j]
          omega
        have := hm j i hji
        rw [V_filter_succ y i j (by simp only [j]; omega)] at this
        linarith
    refine ⟨h0, ?_⟩
    rcases Nat.eq_zero_or_pos d with hd | hd
    · subst hd
      simp
    · let l : Fin d := ⟨d - 1, by omega⟩
      have e : Finset.univ.filter (fun k => k ≤ l) = Finset.univ := by
        ext k
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true,
          Fin.le_iff_val_le_val, l]
        omega
      have := (hb l).2
      rw [e] at this
      exact this

theorem V_volume_S0 (d : ℕ) :
    volume {y : Point d | (∀ i, 0 ≤ y i) ∧ ∑ i, y i ≤ 1}
      = ENNReal.ofReal (1 / (d.factorial : ℝ)) := by
  have hdet : LinearMap.det (Matrix.toLin' (V_N d)) = 1 := by
    rw [LinearMap.det_toLin', V_N_det]
  rw [V_S0_eq, Measure.addHaar_preimage_linearMap volume (by rw [hdet]; norm_num), hdet,
    B_volume_monotone_cube]
  simp

noncomputable def V_M {d : ℕ} (v : Vertices d) : Matrix (Fin d) (Fin d) ℝ :=
  fun i j => v i.succ j - v 0 j

theorem V_L_apply {d : ℕ} (v : Vertices d) (y : Point d) :
    Matrix.toLin' (V_M v).transpose y = ∑ k, y k • (v k.succ - v 0) := by
  funext j
  simp [Matrix.toLin'_apply, Matrix.mulVec, dotProduct, V_M, Finset.sum_apply, mul_comm]

theorem V_simplex_eq {d : ℕ} (v : Vertices d) :
    simplex v = (fun y => v 0 + Matrix.toLin' (V_M v).transpose y) ''
      {y : Point d | (∀ i, 0 ≤ y i) ∧ ∑ i, y i ≤ 1} := by
  rw [V_hull_eq]
  ext x
  simp only [Set.mem_image, V_L_apply, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨μ, ⟨hμ0, hμ1⟩, rfl⟩
    refine ⟨fun k : Fin d => μ k.succ, ⟨fun k => hμ0 _, ?_⟩, ?_⟩
    · rw [Fin.sum_univ_succ] at hμ1
      linarith [hμ0 0]
    · rw [Fin.sum_univ_succ] at hμ1 ⊢
      simp only [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul]
      have : μ 0 = 1 - ∑ k : Fin d, μ k.succ := by linarith
      rw [this, sub_smul, one_smul]
      abel
  · rintro ⟨y, ⟨hy0, hy1⟩, rfl⟩
    refine ⟨Fin.cons (1 - ∑ i, y i) y, ⟨?_, ?_⟩, ?_⟩
    · intro i
      refine Fin.cases ?_ (fun k => ?_) i
      · simp only [Fin.cons_zero]
        linarith
      · simp only [Fin.cons_succ]
        exact hy0 k
    · rw [Fin.sum_univ_succ]
      simp
    · rw [Fin.sum_univ_succ]
      simp only [Fin.cons_zero, Fin.cons_succ, smul_sub, Finset.sum_sub_distrib,
        ← Finset.sum_smul, sub_smul, one_smul]
      abel

theorem V_volume_simplex {d : ℕ} (v : Vertices d) :
    volume (simplex v) = ENNReal.ofReal (simplexVolume v) := by
  rw [V_simplex_eq]
  rw [← Set.image_image (fun x => v 0 + x) (Matrix.toLin' (V_M v).transpose), Set.image_add_left,
    measure_preimage_add, Measure.addHaar_image_linearMap, LinearMap.det_toLin',
    Matrix.det_transpose, V_volume_S0, ← ENNReal.ofReal_mul (abs_nonneg _)]
  unfold simplexVolume V_M
  congr 1
  ring

end OMA.S_mo_233960

open MeasureTheory
namespace OMA.S_mo_233960

lemma M_cvx_isCompact {d : ℕ} (b : Fin (d + 1) → Point d) :
    IsCompact (convexHull ℝ (Set.range b)) :=
  Set.Finite.isCompact_convexHull (𝕜 := ℝ) (Set.finite_range b)

lemma M_cvx_meas {d : ℕ} (b : Fin (d + 1) → Point d) :
    MeasurableSet (convexHull ℝ (Set.range b)) :=
  (M_cvx_isCompact b).isClosed.measurableSet

lemma M_degenerate {d : ℕ} (v : Vertices d) (h : ¬ AffineIndependent ℝ v) :
    volume (simplex v) = 0 := by
  have hne : affineSpan ℝ (Set.range v) ≠ ⊤ := by
    intro htop
    apply h
    rw [affineIndependent_iff_finrank_vectorSpan_eq ℝ v (n := d) (by simp)]
    rw [← direction_affineSpan, htop, AffineSubspace.direction_top, finrank_top]
    simp
  exact measure_mono_null (convexHull_subset_affineSpan _)
    (Measure.addHaar_affineSubspace _ _ hne)

lemma M_coord_hom {d : ℕ} (b : AffineBasis (Fin (d + 1)) ℝ (Point d)) (c : Fin (d + 1))
    (p x : Point d) (s : ℝ) :
    b.coord c (p + s • (x - p)) = b.coord c p + s * (b.coord c x - b.coord c p) := by
  have h1 := (b.coord c).linearMap_vsub (p + s • (x - p)) p
  have h2 := (b.coord c).linearMap_vsub x p
  simp only [vsub_eq_sub, add_sub_cancel_left, map_smul, smul_eq_mul] at h1 h2
  rw [h2] at h1
  linarith

lemma M_coord_le_one {d : ℕ} (b : AffineBasis (Fin (d + 1)) ℝ (Point d)) (a : Fin (d + 1))
    (x : Point d) (hx : x ∈ convexHull ℝ (Set.range b)) : b.coord a x ≤ 1 := by
  rw [b.convexHull_eq_nonneg_coord] at hx
  rw [← b.sum_coord_apply_eq_one x]
  exact Finset.single_le_sum (fun c _ => hx c) (Finset.mem_univ a)

lemma M_image_hom {d : ℕ} (b : AffineBasis (Fin (d + 1)) ℝ (Point d)) (a : Fin (d + 1))
    {s : ℝ} (hs0 : 0 < s) (hs1 : s ≤ 1) :
    (fun x => b a + s • (x - b a)) '' convexHull ℝ (Set.range b) =
      convexHull ℝ (Set.range b) ∩ {x | 1 - s ≤ b.coord a x} := by
  rw [b.convexHull_eq_nonneg_coord]
  ext y
  simp only [Set.mem_image, Set.mem_ofPred_eq, Set.mem_inter_iff]
  constructor
  · rintro ⟨x, hx, rfl⟩
    refine ⟨fun c => ?_, ?_⟩
    · rw [M_coord_hom]
      by_cases hc : c = a
      · subst hc
        rw [b.coord_apply_eq]
        nlinarith [hx c]
      · rw [b.coord_apply_ne hc]
        nlinarith [hx c]
    · rw [M_coord_hom, b.coord_apply_eq]
      nlinarith [hx a]
  · rintro ⟨hy, hya⟩
    refine ⟨b a + s⁻¹ • (y - b a), fun c => ?_, ?_⟩
    · rw [M_coord_hom]
      by_cases hc : c = a
      · subst hc
        rw [b.coord_apply_eq]
        have : s⁻¹ * (b.coord c y - 1) ≥ -1 := by
          rw [ge_iff_le, ← mul_le_mul_iff_of_pos_left hs0]
          rw [← mul_assoc, mul_inv_cancel₀ hs0.ne']
          linarith
        linarith
      · rw [b.coord_apply_ne hc]
        have := hy c
        positivity
    · simp only [add_sub_cancel_left, smul_smul, mul_inv_cancel₀ hs0.ne', one_smul]
      abel

lemma M_lintegral_image_hom {d : ℕ} (c : Point d) {s : ℝ} (hs : 0 < s) (S : Set (Point d))
    (hS : MeasurableSet S) (g : Point d → ENNReal) :
    ∫⁻ x in (fun x => c + s • (x - c)) '' S, g x =
      ENNReal.ofReal (s ^ d) * ∫⁻ x in S, g (c + s • (x - c)) := by
  rw [lintegral_image_eq_lintegral_abs_det_fderiv_mul volume hS
    (f' := fun _ => s • ContinuousLinearMap.id ℝ (Point d))]
  · have hdet : (s • ContinuousLinearMap.id ℝ (Point d)).det = s ^ d := by
      rw [ContinuousLinearMap.det, ContinuousLinearMap.toLinearMap_smul, ContinuousLinearMap.coe_id,
        LinearMap.det_smul, LinearMap.det_id, mul_one, Module.finrank_fin_fun]
    simp only [hdet, abs_pow, abs_of_pos hs]
    rw [lintegral_const_mul']
    exact ENNReal.ofReal_ne_top
  · intro x _
    exact ((((hasFDerivAt_id x).sub_const c).const_smul s).const_add c).hasFDerivWithinAt
  · intro x _ y _ h
    simpa [hs.ne'] using h

lemma M_layercake {d : ℕ} (S : Set (Point d)) (hS : MeasurableSet S) (f : Point d → ℝ)
    (hf : Measurable f) (hfS : ∀ x ∈ S, 0 ≤ f x) (w : Point d → ENNReal) (hw : Measurable w) :
    ∫⁻ x in S, w x * ENNReal.ofReal (f x) =
      ∫⁻ t in Set.Ioi 0, ∫⁻ x in S ∩ {x | t ≤ f x}, w x := by
  have h1 := lintegral_eq_lintegral_meas_le ((volume.restrict S).withDensity w) ?_ hf.aemeasurable
  · have h2 := lintegral_withDensity_eq_lintegral_mul (volume.restrict S) hw
      (show Measurable (fun x => ENNReal.ofReal (f x)) from ENNReal.measurable_ofReal.comp hf)
    rw [h2] at h1
    rw [show (fun x => w x * ENNReal.ofReal (f x)) = w * (fun x => ENNReal.ofReal (f x)) from rfl,
      h1]
    apply setLIntegral_congr_fun measurableSet_Ioi
    intro t _
    dsimp only
    rw [withDensity_apply _ (measurableSet_le measurable_const hf),
      Measure.restrict_restrict (measurableSet_le measurable_const hf), Set.inter_comm]
  · apply (withDensity_absolutelyContinuous _ _).ae_le
    exact (ae_restrict_iff' hS).mpr (Filter.Eventually.of_forall hfS)

lemma M_beta (m : ℕ) :
    ∫⁻ t in Set.Ioo (0 : ℝ) 1, ENNReal.ofReal ((1 - t) ^ m) =
      ENNReal.ofReal (1 / ((m : ℝ) + 1)) := by
  rw [← ofReal_integral_eq_lintegral_ofReal]
  · congr 1
    rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one,
      intervalIntegral.integral_comp_sub_left (fun x => x ^ m) 1]
    simp [integral_pow]
  · exact (by fun_prop : Continuous fun t : ℝ => (1 - t) ^ m).integrableOn_Icc.mono_set
      Set.Ioo_subset_Icc_self
  · exact (ae_restrict_iff' measurableSet_Ioo).mpr
      (Filter.Eventually.of_forall fun t ht => pow_nonneg (by linarith [ht.2]) _)

lemma M_key {d : ℕ} (b : AffineBasis (Fin (d + 1)) ℝ (Point d)) (a : Fin (d + 1)) (n : ℕ)
    (w : Point d → ENNReal) (hw : Measurable w)
    (hscale : ∀ s : ℝ, 0 < s → s ≤ 1 → ∀ x ∈ convexHull ℝ (Set.range b),
      w (b a + s • (x - b a)) = ENNReal.ofReal (s ^ n) * w x) :
    ∫⁻ x in convexHull ℝ (Set.range b), w x * ENNReal.ofReal (b.coord a x) =
      ENNReal.ofReal (1 / ((d : ℝ) + n + 1)) * ∫⁻ x in convexHull ℝ (Set.range b), w x := by
  have hΔ := M_cvx_meas (⇑b)
  have hcm : Measurable (b.coord a) :=
    (AffineMap.continuous_of_finiteDimensional (b.coord a)).measurable
  rw [M_layercake _ hΔ (b.coord a) hcm (fun x hx => (b.convexHull_eq_nonneg_coord ▸ hx) a) w hw]
  set W := ∫⁻ x in convexHull ℝ (Set.range b), w x
  have hF : ∀ t ∈ Set.Ioo (0 : ℝ) 1,
      ∫⁻ x in convexHull ℝ (Set.range b) ∩ {x | t ≤ b.coord a x}, w x =
        ENNReal.ofReal ((1 - t) ^ (d + n)) * W := by
    intro t ht
    have h := M_image_hom b a (s := 1 - t) (by linarith [ht.2]) (by linarith [ht.1])
    rw [sub_sub_cancel] at h
    rw [← h, M_lintegral_image_hom (b a) (by linarith [ht.2]) _ hΔ,
      setLIntegral_congr_fun hΔ (fun x hx => hscale (1 - t) (by linarith [ht.2])
        (by linarith [ht.1]) x hx),
      lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← mul_assoc,
      ← ENNReal.ofReal_mul (pow_nonneg (by linarith [ht.2]) _), pow_add]
  have hG : ∀ t : ℝ, 1 < t →
      ∫⁻ x in convexHull ℝ (Set.range b) ∩ {x | t ≤ b.coord a x}, w x = 0 := by
    intro t ht
    have : convexHull ℝ (Set.range b) ∩ {x | t ≤ b.coord a x} = ∅ := by
      ext x
      simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false,
        not_and, not_le]
      intro hx
      linarith [M_coord_le_one b a x hx]
    rw [this, Measure.restrict_empty, lintegral_zero_measure]
  have hae : ∀ᵐ t ∂(volume : Measure ℝ), t ∈ ({1}ᶜ : Set ℝ) :=
    compl_mem_ae_iff.mpr (measure_singleton 1)
  calc ∫⁻ t in Set.Ioi 0, ∫⁻ x in convexHull ℝ (Set.range b) ∩ {x | t ≤ b.coord a x}, w x
      = ∫⁻ t in Set.Ioi 0,
          (Set.Ioo (0 : ℝ) 1).indicator (fun t => ENNReal.ofReal ((1 - t) ^ (d + n)) * W) t := by
        apply setLIntegral_congr_fun_ae measurableSet_Ioi
        filter_upwards [hae] with t ht1 ht0
        rcases lt_or_gt_of_ne (show t ≠ 1 from ht1) with h | h
        · rw [Set.indicator_of_mem (show t ∈ Set.Ioo (0 : ℝ) 1 from ⟨ht0, h⟩), hF t ⟨ht0, h⟩]
        · rw [Set.indicator_of_notMem (fun hh : t ∈ Set.Ioo (0 : ℝ) 1 => by linarith [hh.2]),
            hG t h]
    _ = ∫⁻ t in Set.Ioo (0 : ℝ) 1, ENNReal.ofReal ((1 - t) ^ (d + n)) * W := by
        rw [lintegral_indicator measurableSet_Ioo, Measure.restrict_restrict measurableSet_Ioo,
          Set.inter_eq_left.mpr Set.Ioo_subset_Ioi_self]
    _ = ENNReal.ofReal (1 / ((d : ℝ) + n + 1)) * W := by
        rw [lintegral_mul_const _ (by fun_prop), M_beta, mul_comm]
        push_cast
        ring_nf

lemma M_coord_nonneg {d : ℕ} (b : AffineBasis (Fin (d + 1)) ℝ (Point d)) (a : Fin (d + 1))
    (x : Point d) (hx : x ∈ convexHull ℝ (Set.range b)) : 0 ≤ b.coord a x :=
  (b.convexHull_eq_nonneg_coord ▸ hx) a

lemma M_coord_cont {d : ℕ} (b : AffineBasis (Fin (d + 1)) ℝ (Point d)) (a : Fin (d + 1)) :
    Continuous (b.coord a) :=
  AffineMap.continuous_of_finiteDimensional (b.coord a)

lemma M_lint_coord {d : ℕ} (b : AffineBasis (Fin (d + 1)) ℝ (Point d)) (a : Fin (d + 1)) :
    ∫⁻ x in convexHull ℝ (Set.range b), ENNReal.ofReal (b.coord a x) =
      ENNReal.ofReal (1 / ((d : ℝ) + 1)) * volume (convexHull ℝ (Set.range b)) := by
  have h := M_key b a 0 (fun _ => 1) measurable_const (by simp)
  simp only [one_mul, CharP.cast_eq_zero, add_zero, setLIntegral_const] at h
  exact h

lemma M_lint_coord_mul {d : ℕ} (b : AffineBasis (Fin (d + 1)) ℝ (Point d)) (a c : Fin (d + 1))
    (hac : a ≠ c) :
    ∫⁻ x in convexHull ℝ (Set.range b), ENNReal.ofReal (b.coord a x * b.coord c x) =
      ENNReal.ofReal (1 / (((d : ℝ) + 1) * ((d : ℝ) + 2))) *
        volume (convexHull ℝ (Set.range b)) := by
  have hΔ := M_cvx_meas (⇑b)
  have h := M_key b a 1 (fun x => ENNReal.ofReal (b.coord c x))
    (ENNReal.measurable_ofReal.comp (M_coord_cont b c).measurable) (by
      intro s hs0 _ x _
      rw [M_coord_hom, b.coord_apply_ne (Ne.symm hac), pow_one, ← ENNReal.ofReal_mul hs0.le]
      ring_nf)
  rw [M_lint_coord b c] at h
  rw [setLIntegral_congr_fun hΔ (fun x hx => by
      rw [ENNReal.ofReal_mul (M_coord_nonneg b a x hx), mul_comm]), h,
    ← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
  congr 2
  push_cast
  field_simp
  ring

lemma M_int_coord {d : ℕ} (b : AffineBasis (Fin (d + 1)) ℝ (Point d)) (a : Fin (d + 1)) :
    ∫ x in convexHull ℝ (Set.range b), b.coord a x =
      (volume (convexHull ℝ (Set.range b))).toReal / ((d : ℝ) + 1) := by
  have hΔ := M_cvx_meas (⇑b)
  rw [integral_eq_lintegral_of_nonneg_ae
    ((ae_restrict_iff' hΔ).mpr (Filter.Eventually.of_forall (M_coord_nonneg b a)))
    (M_coord_cont b a).aestronglyMeasurable, M_lint_coord, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (by positivity)]
  ring

lemma M_int_coord_mul_ne {d : ℕ} (b : AffineBasis (Fin (d + 1)) ℝ (Point d)) (a c : Fin (d + 1))
    (hac : a ≠ c) :
    ∫ x in convexHull ℝ (Set.range b), b.coord a x * b.coord c x =
      (volume (convexHull ℝ (Set.range b))).toReal / (((d : ℝ) + 1) * ((d : ℝ) + 2)) := by
  have hΔ := M_cvx_meas (⇑b)
  rw [integral_eq_lintegral_of_nonneg_ae
    ((ae_restrict_iff' hΔ).mpr (Filter.Eventually.of_forall
      (fun x hx => mul_nonneg (M_coord_nonneg b a x hx) (M_coord_nonneg b c x hx))))
    ((M_coord_cont b a).mul (M_coord_cont b c)).aestronglyMeasurable, M_lint_coord_mul b a c hac,
    ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)]
  ring

lemma M_integrableOn {d : ℕ} (b : AffineBasis (Fin (d + 1)) ℝ (Point d)) (f : Point d → ℝ)
    (hf : Continuous f) : IntegrableOn f (convexHull ℝ (Set.range b)) :=
  hf.continuousOn.integrableOn_compact (M_cvx_isCompact (⇑b))

lemma M_int_coord_mul {d : ℕ} (b : AffineBasis (Fin (d + 1)) ℝ (Point d)) (a c : Fin (d + 1)) :
    ∫ x in convexHull ℝ (Set.range b), b.coord a x * b.coord c x =
      (volume (convexHull ℝ (Set.range b))).toReal / (((d : ℝ) + 1) * ((d : ℝ) + 2)) +
        if a = c then (volume (convexHull ℝ (Set.range b))).toReal /
          (((d : ℝ) + 1) * ((d : ℝ) + 2)) else 0 := by
  by_cases hac : a = c
  · subst hac
    rw [if_pos rfl]
    have hsum : ∀ x, b.coord a x = ∑ c, b.coord a x * b.coord c x := by
      intro x
      rw [← Finset.mul_sum, b.sum_coord_apply_eq_one, mul_one]
    have h1 : ∫ x in convexHull ℝ (Set.range b), ∑ c, b.coord a x * b.coord c x =
        (volume (convexHull ℝ (Set.range b))).toReal / ((d : ℝ) + 1) := by
      simp only [← hsum]
      exact M_int_coord b a
    rw [integral_finsetSum _ (fun c _ => M_integrableOn b (fun x => b.coord a x * b.coord c x)
      ((M_coord_cont b a).mul (M_coord_cont b c))),
      ← Finset.add_sum_erase _ _ (Finset.mem_univ a)] at h1
    rw [Finset.sum_congr rfl (fun c hc => M_int_coord_mul_ne b a c
      (Ne.symm (Finset.ne_of_mem_erase hc)))] at h1
    rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ a), Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul] at h1
    push_cast at h1
    have hd1 : (d : ℝ) + 1 ≠ 0 := by positivity
    have hd2 : (d : ℝ) + 2 ≠ 0 := by positivity
    field_simp at h1 ⊢
    linear_combination h1
  · rw [if_neg hac, add_zero, M_int_coord_mul_ne b a c hac]

lemma M_basis_of {d : ℕ} (v : Vertices d) (hind : AffineIndependent ℝ v) :
    ∃ b : AffineBasis (Fin (d + 1)) ℝ (Point d), ⇑b = v :=
  ⟨⟨v, hind, hind.affineSpan_eq_top_iff_card_eq_finrank_add_one.mpr (by simp)⟩, rfl⟩

lemma M_coord_expand {d : ℕ} (b : AffineBasis (Fin (d + 1)) ℝ (Point d)) (x : Point d)
    (j : Fin d) : x j = ∑ a, b.coord a x * b a j := by
  conv_lhs => rw [← b.linear_combination_coord_eq_self x]
  simp [Finset.sum_apply]

theorem M_integral_coord {d : ℕ} (v : Vertices d) (j : Fin d) :
    ∫ x in simplex v, x j = (volume (simplex v)).toReal * coordinateSum v j / ((d : ℝ) + 1) := by
  by_cases hind : AffineIndependent ℝ v
  · obtain ⟨b, rfl⟩ := M_basis_of v hind
    unfold simplex coordinateSum
    have hexp : ∫ x in convexHull ℝ (Set.range b), x j =
        ∫ x in convexHull ℝ (Set.range b), ∑ a, b.coord a x * b a j :=
      integral_congr_ae (Filter.Eventually.of_forall (fun x => M_coord_expand b x j))
    rw [hexp, integral_finsetSum _ (fun a _ => M_integrableOn b (fun x => b.coord a x * b a j)
      ((M_coord_cont b a).mul continuous_const))]
    simp only [integral_mul_const, M_int_coord]
    rw [Finset.mul_sum, Finset.sum_div]
    apply Finset.sum_congr rfl
    intro a _
    ring
  · rw [Measure.restrict_eq_zero.mpr (M_degenerate v hind), M_degenerate v hind]
    simp

theorem M_integral_coord_mul {d : ℕ} (v : Vertices d) (j k : Fin d) :
    ∫ x in simplex v, x j * x k = (volume (simplex v)).toReal *
      (coordinateSum v j * coordinateSum v k + ∑ l, v l j * v l k) /
        (((d : ℝ) + 1) * ((d : ℝ) + 2)) := by
  by_cases hind : AffineIndependent ℝ v
  · obtain ⟨b, rfl⟩ := M_basis_of v hind
    unfold simplex coordinateSum
    have hexp : ∀ x : Point d, x j * x k =
        ∑ a, ∑ c, b.coord a x * b.coord c x * (b a j * b c k) := by
      intro x
      rw [M_coord_expand b x j, M_coord_expand b x k, Finset.sum_mul_sum]
      apply Finset.sum_congr rfl
      intro a _
      apply Finset.sum_congr rfl
      intro c _
      ring
    rw [integral_congr_ae (Filter.Eventually.of_forall hexp), integral_finsetSum _ (fun a _ => ?_)]
    · simp only [fun a => integral_finsetSum (μ := volume.restrict (convexHull ℝ (Set.range b)))
        (Finset.univ) (f := fun c x => b.coord a x * b.coord c x * (b a j * b c k))
        (fun c _ => M_integrableOn b _
          (((M_coord_cont b a).mul (M_coord_cont b c)).mul continuous_const))]
      simp only [integral_mul_const, M_int_coord_mul]
      set K := (volume (convexHull ℝ (Set.range b))).toReal / (((d : ℝ) + 1) * ((d : ℝ) + 2))
      have hK : (volume (convexHull ℝ (Set.range b))).toReal *
          ((∑ i, b i j) * (∑ i, b i k) + ∑ l, b l j * b l k) /
            (((d : ℝ) + 1) * ((d : ℝ) + 2)) =
          K * ((∑ i, b i j) * (∑ i, b i k) + ∑ l, b l j * b l k) := by
        simp only [K]
        ring
      rw [hK, Finset.sum_mul_sum]
      simp only [add_mul, ite_mul, zero_mul, Finset.sum_add_distrib, Finset.sum_ite_eq,
        Finset.mem_univ, if_true, mul_add, Finset.mul_sum]
    · exact (integrable_finsetSum _ (fun c _ => M_integrableOn b _
        (((M_coord_cont b a).mul (M_coord_cont b c)).mul continuous_const)))
  · rw [Measure.restrict_eq_zero.mpr (M_degenerate v hind), M_degenerate v hind]
    simp

end OMA.S_mo_233960

open MeasureTheory
namespace OMA.S_mo_233960

def T_Tri {d : ℕ} (S : Set (Point d)) : Prop :=
  ∃ L : List (Vertices d), S = (⋃ v ∈ L, simplex v) ∧
    L.Pairwise (fun u v => volume (simplex u ∩ simplex v) = 0)

lemma T_tri_empty {d : ℕ} : T_Tri (∅ : Set (Point d)) :=
  ⟨[], by simp, List.Pairwise.nil⟩

lemma T_tri_simplex {d : ℕ} (v : Vertices d) : T_Tri (simplex v) :=
  ⟨[v], by simp, List.pairwise_singleton _ _⟩

lemma T_sub_bu {d : ℕ} (L : List (Vertices d)) {u : Vertices d} (hu : u ∈ L) :
    simplex u ⊆ ⋃ v ∈ L, simplex v := fun _ hx => Set.mem_iUnion₂.2 ⟨u, hu, hx⟩

lemma T_tri_union {d : ℕ} {S₁ S₂ : Set (Point d)} (h₁ : T_Tri S₁) (h₂ : T_Tri S₂)
    (h : volume (S₁ ∩ S₂) = 0) : T_Tri (S₁ ∪ S₂) := by
  obtain ⟨L₁, rfl, hL₁⟩ := h₁
  obtain ⟨L₂, rfl, hL₂⟩ := h₂
  refine ⟨L₁ ++ L₂, ?_, ?_⟩
  · ext x
    simp only [Set.mem_union, Set.mem_iUnion, List.mem_append, exists_prop]
    constructor
    · rintro (⟨v, hv, hx⟩ | ⟨v, hv, hx⟩)
      exacts [⟨v, Or.inl hv, hx⟩, ⟨v, Or.inr hv, hx⟩]
    · rintro ⟨v, hv | hv, hx⟩
      exacts [Or.inl ⟨v, hv, hx⟩, Or.inr ⟨v, hv, hx⟩]
  · rw [List.pairwise_append]
    refine ⟨hL₁, hL₂, fun u hu v hv => measure_mono_null ?_ h⟩
    exact Set.inter_subset_inter (T_sub_bu L₁ hu) (T_sub_bu L₂ hv)

lemma T_null_bu {d : ℕ} (v : Vertices d) (L : List (Vertices d))
    (h : ∀ u ∈ L, volume (simplex v ∩ simplex u) = 0) :
    volume (simplex v ∩ ⋃ u ∈ L, simplex u) = 0 := by
  induction L with
  | nil => simp
  | cons a L ih =>
    have e : simplex v ∩ ⋃ u ∈ a :: L, simplex u =
        (simplex v ∩ simplex a) ∪ (simplex v ∩ ⋃ u ∈ L, simplex u) := by
      ext x
      simp only [Set.mem_inter_iff, Set.mem_union, Set.mem_iUnion, List.mem_cons, exists_prop]
      constructor
      · rintro ⟨hx, u, rfl | hu, hxu⟩
        exacts [Or.inl ⟨hx, hxu⟩, Or.inr ⟨hx, u, hu, hxu⟩]
      · rintro (⟨hx, hxa⟩ | ⟨hx, u, hu, hxu⟩)
        exacts [⟨hx, a, Or.inl rfl, hxa⟩, ⟨hx, u, Or.inr hu, hxu⟩]
    rw [e]
    exact measure_union_null (h a List.mem_cons_self)
      (ih fun u hu => h u (List.mem_cons_of_mem a hu))

lemma T_tri_inter {d : ℕ} {H : Set (Point d)} (hH : ∀ v : Vertices d, T_Tri (simplex v ∩ H))
    {S : Set (Point d)} (hS : T_Tri S) : T_Tri (S ∩ H) := by
  obtain ⟨L, rfl, hL⟩ := hS
  induction L with
  | nil => simpa using (T_tri_empty (d := d))
  | cons v L ih =>
    rw [List.pairwise_cons] at hL
    have e : (⋃ u ∈ v :: L, simplex u) ∩ H =
        (simplex v ∩ H) ∪ ((⋃ u ∈ L, simplex u) ∩ H) := by
      ext x
      simp only [Set.mem_inter_iff, Set.mem_union, Set.mem_iUnion, List.mem_cons, exists_prop]
      constructor
      · rintro ⟨⟨u, rfl | hu, hxu⟩, hx⟩
        exacts [Or.inl ⟨hxu, hx⟩, Or.inr ⟨⟨u, hu, hxu⟩, hx⟩]
      · rintro (⟨hxa, hx⟩ | ⟨⟨u, hu, hxu⟩, hx⟩)
        exacts [⟨⟨v, Or.inl rfl, hxa⟩, hx⟩, ⟨⟨u, Or.inr hu, hxu⟩, hx⟩]
    rw [e]
    refine T_tri_union (hH v) (ih hL.2) (measure_mono_null ?_ (T_null_bu v L hL.1))
    exact Set.inter_subset_inter Set.inter_subset_left Set.inter_subset_left

lemma T_isLin {d : ℕ} (w : Point d) : IsLinearMap ℝ (fun x : Point d => w ⬝ᵥ x) :=
  ⟨fun x y => dotProduct_add w x y, fun c x => dotProduct_smul c w x⟩

lemma T_convex_le {d : ℕ} (w : Point d) (c : ℝ) : Convex ℝ {x : Point d | w ⬝ᵥ x ≤ c} :=
  convex_halfSpace_le (T_isLin w) c

lemma T_convex_ge {d : ℕ} (w : Point d) (c : ℝ) : Convex ℝ {x : Point d | c ≤ w ⬝ᵥ x} :=
  convex_halfSpace_ge (T_isLin w) c

lemma T_convex_gt {d : ℕ} (w : Point d) (c : ℝ) : Convex ℝ {x : Point d | c < w ⬝ᵥ x} :=
  convex_halfSpace_gt (T_isLin w) c

lemma T_convex_simplex {d : ℕ} (v : Vertices d) : Convex ℝ (simplex v) :=
  convex_convexHull ℝ _

lemma T_vert_mem {d : ℕ} (v : Vertices d) (k : Fin (d + 1)) : v k ∈ simplex v :=
  subset_convexHull ℝ _ (Set.mem_range_self k)

lemma T_simplex_sub {d : ℕ} {v : Vertices d} {S : Set (Point d)} (hS : Convex ℝ S)
    (h : ∀ k, v k ∈ S) : simplex v ⊆ S :=
  convexHull_min (Set.range_subset_iff.2 h) hS

lemma T_mem_of_weights {d : ℕ} (v : Vertices d) (μ : Fin (d + 1) → ℝ) (h0 : ∀ k, 0 ≤ μ k)
    (h1 : ∑ k, μ k = 1) : ∑ k, μ k • v k ∈ simplex v :=
  (T_convex_simplex v).sum_mem (fun k _ => h0 k) h1 (fun k _ => T_vert_mem v k)

lemma T_weights_of_mem {d : ℕ} {v : Vertices d} {x : Point d} (hx : x ∈ simplex v) :
    ∃ μ : Fin (d + 1) → ℝ, (∀ k, 0 ≤ μ k) ∧ ∑ k, μ k = 1 ∧ ∑ k, μ k • v k = x := by
  classical
  unfold simplex at hx
  rw [convexHull_range_eq_exists_affineCombination] at hx
  obtain ⟨s, w, hw0, hw1, rfl⟩ := hx
  refine ⟨fun k => if k ∈ s then w k else 0, fun k => ?_, ?_, ?_⟩
  · dsimp only
    split_ifs with h
    exacts [hw0 k h, le_rfl]
  · rw [Finset.sum_ite_mem, Finset.univ_inter, hw1]
  · rw [Finset.affineCombination_eq_linear_combination s v w hw1]
    simp only [ite_smul, zero_smul]
    rw [Finset.sum_ite_mem, Finset.univ_inter]

lemma T_dot_sum {d : ℕ} (w : Point d) (μ : Fin (d + 1) → ℝ) (v : Vertices d) :
    w ⬝ᵥ (∑ k, μ k • v k) = ∑ k, μ k * (w ⬝ᵥ v k) := by
  rw [dotProduct_sum]
  simp [dotProduct_smul]

lemma T_null_hyp {d : ℕ} (w : Point d) (hw : w ≠ 0) (c : ℝ) :
    volume {x : Point d | w ⬝ᵥ x = c} = 0 := by
  let f : Point d →ₗ[ℝ] ℝ :=
    { toFun := fun x => w ⬝ᵥ x, map_add' := dotProduct_add w,
      map_smul' := fun r x => dotProduct_smul r w x }
  have hww : w ⬝ᵥ w ≠ 0 := fun h => hw (dotProduct_self_eq_zero.1 h)
  let x₀ : Point d := (c / (w ⬝ᵥ w)) • w
  have hx₀ : w ⬝ᵥ x₀ = c := by
    simp only [x₀, dotProduct_smul, smul_eq_mul]
    field_simp
  let s : AffineSubspace ℝ (Point d) := AffineSubspace.mk' x₀ (LinearMap.ker f)
  have hs : (s : Set (Point d)) = {x | w ⬝ᵥ x = c} := by
    ext x
    simp only [SetLike.mem_coe, s, AffineSubspace.mem_mk', LinearMap.mem_ker, f,
      LinearMap.coe_mk, AddHom.coe_mk, vsub_eq_sub, dotProduct_sub, hx₀, sub_eq_zero,
      Set.mem_ofPred_eq]
  rw [← hs]
  apply Measure.addHaar_affineSubspace
  intro htop
  have h1 : s.direction = ⊤ := by rw [htop]; exact AffineSubspace.direction_top ℝ _ _
  rw [AffineSubspace.direction_mk'] at h1
  have hw' : w ∈ LinearMap.ker f := by rw [h1]; trivial
  exact hww hw'

lemma T_exists_normal {d : ℕ} (v : Vertices d) (p : Point d) {i j : Fin (d + 1)} (hij : i ≠ j) :
    ∃ w : Point d, w ≠ 0 ∧ ∀ k, k ≠ i → k ≠ j → w ⬝ᵥ (v k - p) = 0 := by
  classical
  let M : Matrix (Fin d) (Fin d) ℝ :=
    fun r => if i.succAbove r = j then 0 else v (i.succAbove r) - p
  have hdet : M.det = 0 := by
    obtain ⟨r, hr⟩ := Fin.exists_succAbove_eq hij.symm
    exact Matrix.det_eq_zero_of_row_eq_zero r (fun l => by simp [M, hr])
  obtain ⟨w, hw0, hw⟩ := Matrix.exists_mulVec_eq_zero_iff.2 hdet
  refine ⟨w, hw0, fun k hki hkj => ?_⟩
  obtain ⟨r, rfl⟩ := Fin.exists_succAbove_eq hki
  have := congrFun hw r
  simp only [Matrix.mulVec, M, hkj, if_false, Pi.zero_apply] at this
  rw [dotProduct_comm]
  exact this

lemma T_sum_split2 {ι M : Type*} [Fintype ι] [DecidableEq ι] [AddCommMonoid M] (f : ι → M)
    {i j : ι} (hij : i ≠ j) :
    ∑ k, f k = f i + f j + ∑ k ∈ (Finset.univ.erase i).erase j, f k := by
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),
    ← Finset.add_sum_erase _ _ (Finset.mem_erase.2 ⟨hij.symm, Finset.mem_univ j⟩), add_assoc]

lemma T_cover_aux {d : ℕ} (v : Vertices d) {i j : Fin (d + 1)} (hij : i ≠ j) {t : ℝ}
    (ht1 : t < 1) (μ : Fin (d + 1) → ℝ) (h0 : ∀ k, 0 ≤ μ k)
    (h1 : ∑ k, μ k = 1) (hle : t * μ i ≤ (1 - t) * μ j) :
    ∑ k, μ k • v k ∈ simplex (Function.update v i ((1 - t) • v i + t • v j)) := by
  classical
  set p := (1 - t) • v i + t • v j with hp
  have h1t : 0 < 1 - t := by linarith
  let ν : Fin (d + 1) → ℝ := fun k =>
    if k = i then μ i / (1 - t) else if k = j then μ j - t * μ i / (1 - t) else μ k
  have hνi : ν i = μ i / (1 - t) := by simp [ν]
  have hνj : ν j = μ j - t * μ i / (1 - t) := by simp [ν, hij.symm]
  have hνk : ∀ k ∈ (Finset.univ.erase i).erase j, ν k = μ k := by
    intro k hk
    simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hk
    simp [ν, hk.1, hk.2]
  have key : ∑ k, ν k • Function.update v i p k = ∑ k, μ k • v k := by
    rw [T_sum_split2 (fun k => ν k • Function.update v i p k) hij,
      T_sum_split2 (fun k => μ k • v k) hij]
    have hrest : ∑ k ∈ (Finset.univ.erase i).erase j, ν k • Function.update v i p k =
        ∑ k ∈ (Finset.univ.erase i).erase j, μ k • v k := by
      apply Finset.sum_congr rfl
      intro k hk
      rw [hνk k hk]
      simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hk
      rw [Function.update_of_ne hk.2]
    simp only [hrest, Function.update_self, Function.update_of_ne hij.symm, hνi, hνj]
    congr 1
    ext l
    simp only [hp, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    field_simp
    ring
  rw [← key]
  apply T_mem_of_weights
  · intro k
    simp only [ν]
    split_ifs
    · exact div_nonneg (h0 i) h1t.le
    · rw [sub_nonneg, div_le_iff₀ h1t]
      linarith
    · exact h0 k
  · rw [T_sum_split2 ν hij, Finset.sum_congr rfl hνk, hνi, hνj]
    rw [T_sum_split2 μ hij] at h1
    have : μ i / (1 - t) + (μ j - t * μ i / (1 - t)) = μ i + μ j := by
      field_simp
      ring
    linarith

lemma T_cover {d : ℕ} (v : Vertices d) {i j : Fin (d + 1)} (hij : i ≠ j) {t : ℝ}
    (ht0 : 0 < t) (ht1 : t < 1) :
    simplex v ⊆ simplex (Function.update v i ((1 - t) • v i + t • v j)) ∪
      simplex (Function.update v j ((1 - t) • v i + t • v j)) := by
  intro x hx
  obtain ⟨μ, h0, h1, rfl⟩ := T_weights_of_mem hx
  rcases le_total (t * μ i) ((1 - t) * μ j) with h | h
  · exact Or.inl (T_cover_aux v hij ht1 μ h0 h1 h)
  · right
    have e : (1 - t) • v i + t • v j = (1 - (1 - t)) • v j + (1 - t) • v i := by
      rw [sub_sub_cancel, add_comm]
    rw [e]
    exact T_cover_aux v hij.symm (by linarith) μ h0 h1
      (by rw [sub_sub_cancel]; linarith)

lemma T_piece_sub {d : ℕ} (v : Vertices d) (i : Fin (d + 1)) {p : Point d}
    (hp : p ∈ simplex v) : simplex (Function.update v i p) ⊆ simplex v := by
  apply T_simplex_sub (T_convex_simplex v)
  intro k
  by_cases h : k = i
  · rw [h, Function.update_self]
    exact hp
  · rw [Function.update_of_ne h]
    exact T_vert_mem v k

lemma T_overlap {d : ℕ} (v : Vertices d) {i j : Fin (d + 1)} (hij : i ≠ j) {t : ℝ}
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    volume (simplex (Function.update v i ((1 - t) • v i + t • v j)) ∩
      simplex (Function.update v j ((1 - t) • v i + t • v j))) = 0 := by
  set p := (1 - t) • v i + t • v j with hp
  obtain ⟨w₀, hw₀, hw₀k⟩ := T_exists_normal v p hij
  obtain ⟨w, hw, hwk, hα⟩ : ∃ w : Point d, w ≠ 0 ∧
      (∀ k, k ≠ i → k ≠ j → w ⬝ᵥ (v k - p) = 0) ∧ w ⬝ᵥ v i ≤ w ⬝ᵥ v j := by
    rcases le_total (w₀ ⬝ᵥ v i) (w₀ ⬝ᵥ v j) with h | h
    · exact ⟨w₀, hw₀, hw₀k, h⟩
    · refine ⟨-w₀, neg_ne_zero.2 hw₀, fun k hki hkj => ?_, ?_⟩
      · rw [neg_dotProduct, hw₀k k hki hkj, neg_zero]
      · rw [neg_dotProduct, neg_dotProduct]
        exact neg_le_neg h
  have hwp : w ⬝ᵥ p = (1 - t) * (w ⬝ᵥ v i) + t * (w ⬝ᵥ v j) := by
    rw [hp, dotProduct_add, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul]
  have hk : ∀ k, k ≠ i → k ≠ j → w ⬝ᵥ v k = w ⬝ᵥ p := fun k hki hkj => by
    have := hwk k hki hkj
    rw [dotProduct_sub, sub_eq_zero] at this
    exact this
  apply measure_mono_null _ (T_null_hyp w hw (w ⬝ᵥ p))
  rintro x ⟨hx1, hx2⟩
  have A : w ⬝ᵥ p ≤ w ⬝ᵥ x := by
    refine T_simplex_sub (T_convex_ge w _) (fun k => ?_) hx1
    show w ⬝ᵥ p ≤ w ⬝ᵥ Function.update v i p k
    by_cases hki : k = i
    · rw [hki, Function.update_self]
    · rw [Function.update_of_ne hki]
      by_cases hkj : k = j
      · rw [hkj, hwp]
        nlinarith [mul_nonneg (sub_nonneg.2 ht1) (sub_nonneg.2 hα)]
      · rw [hk k hki hkj]
  have B : w ⬝ᵥ x ≤ w ⬝ᵥ p := by
    refine T_simplex_sub (T_convex_le w _) (fun k => ?_) hx2
    show w ⬝ᵥ Function.update v j p k ≤ w ⬝ᵥ p
    by_cases hkj : k = j
    · rw [hkj, Function.update_self]
    · rw [Function.update_of_ne hkj]
      by_cases hki : k = i
      · rw [hki, hwp]
        nlinarith [mul_nonneg ht0 (sub_nonneg.2 hα)]
      · rw [hk k hki hkj]
  exact le_antisymm B A

lemma T_face {d : ℕ} (v : Vertices d) (w : Point d) (c : ℝ) (hall : ∀ k, c ≤ w ⬝ᵥ v k) :
    T_Tri (simplex v ∩ {x | w ⬝ᵥ x ≤ c}) := by
  classical
  by_cases hz : ∃ z, w ⬝ᵥ v z = c
  · obtain ⟨z, hz⟩ := hz
    let v' : Vertices d := fun k => if w ⬝ᵥ v k = c then v k else v z
    have hv' : ∀ k, w ⬝ᵥ v' k = c := fun k => by
      simp only [v']
      split_ifs with h
      exacts [h, hz]
    have e : simplex v ∩ {x | w ⬝ᵥ x ≤ c} = simplex v' := by
      apply Set.Subset.antisymm
      · rintro x ⟨hx, hxc⟩
        obtain ⟨μ, h0, h1, rfl⟩ := T_weights_of_mem hx
        have hnn : ∀ k ∈ Finset.univ, 0 ≤ μ k * (w ⬝ᵥ v k - c) :=
          fun k _ => mul_nonneg (h0 k) (sub_nonneg.2 (hall k))
        have hs : ∑ k, μ k * (w ⬝ᵥ v k - c) = 0 := by
          apply le_antisymm
          · have : ∑ k, μ k * (w ⬝ᵥ v k - c) = w ⬝ᵥ (∑ k, μ k • v k) - c := by
              rw [T_dot_sum]
              simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, h1, one_mul]
            rw [this]
            have hxc' : w ⬝ᵥ (∑ k, μ k • v k) ≤ c := hxc
            linarith
          · exact Finset.sum_nonneg hnn
        have hterm := (Finset.sum_eq_zero_iff_of_nonneg hnn).1 hs
        have : ∑ k, μ k • v k = ∑ k, μ k • v' k := by
          apply Finset.sum_congr rfl
          intro k _
          simp only [v']
          split_ifs with h
          · rfl
          · have hne : w ⬝ᵥ v k - c ≠ 0 := sub_ne_zero.2 h
            rw [(mul_eq_zero.1 (hterm k (Finset.mem_univ k))).resolve_right hne, zero_smul,
              zero_smul]
        rw [this]
        exact T_mem_of_weights v' μ h0 h1
      · apply T_simplex_sub ((T_convex_simplex v).inter (T_convex_le w c))
        intro k
        refine ⟨?_, ?_⟩
        · simp only [v']
          split_ifs
          exacts [T_vert_mem v k, T_vert_mem v z]
        · show w ⬝ᵥ v' k ≤ c
          rw [hv' k]
    rw [e]
    exact T_tri_simplex v'
  · push Not at hz
    have hsub : simplex v ⊆ {x | c < w ⬝ᵥ x} :=
      T_simplex_sub (T_convex_gt w c) (fun k => lt_of_le_of_ne (hall k) (hz k).symm)
    have e : simplex v ∩ {x | w ⬝ᵥ x ≤ c} = ∅ := by
      ext x
      simp only [Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false, not_and]
      intro hx hxc
      have h1 : c < w ⬝ᵥ x := hsub hx
      have h2 : w ⬝ᵥ x ≤ c := hxc
      linarith
    rw [e]
    exact T_tri_empty

lemma T_filter_update {d : ℕ} (v : Vertices d) (i : Fin (d + 1)) (p : Point d)
    (P : Point d → Prop) [DecidablePred P] (hp : ¬ P p) :
    Finset.univ.filter (fun k => P (Function.update v i p k)) =
      (Finset.univ.filter (fun k => P (v k))).erase i := by
  ext k
  by_cases h : k = i
  · rw [h]
    simp [hp]
  · simp [h]

lemma T_key {d : ℕ} (w : Point d) (c : ℝ) : ∀ (N : ℕ) (v : Vertices d),
    (Finset.univ.filter (fun k => c < w ⬝ᵥ v k)).card *
      (Finset.univ.filter (fun k => w ⬝ᵥ v k < c)).card = N →
    T_Tri (simplex v ∩ {x | w ⬝ᵥ x ≤ c}) := by
  intro N
  induction N using Nat.strong_induction_on with
  | _ N ih =>
  intro v hN
  by_cases hA : ∀ k, w ⬝ᵥ v k ≤ c
  · have : simplex v ∩ {x | w ⬝ᵥ x ≤ c} = simplex v :=
      Set.inter_eq_left.2 (T_simplex_sub (T_convex_le w c) hA)
    rw [this]
    exact T_tri_simplex v
  by_cases hB : ∀ k, c ≤ w ⬝ᵥ v k
  · exact T_face v w c hB
  push Not at hA hB
  obtain ⟨i, hi⟩ := hA
  obtain ⟨j, hj⟩ := hB
  have hij : i ≠ j := by
    rintro rfl
    linarith
  have hden : 0 < w ⬝ᵥ v i - w ⬝ᵥ v j := by linarith
  set t := (w ⬝ᵥ v i - c) / (w ⬝ᵥ v i - w ⬝ᵥ v j) with ht
  have ht0 : 0 < t := div_pos (by linarith) hden
  have ht1 : t < 1 := by
    rw [ht, div_lt_one hden]
    linarith
  set p := (1 - t) • v i + t • v j with hp
  have hpc : w ⬝ᵥ p = c := by
    rw [hp, dotProduct_add, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul, ht]
    field_simp
    ring
  have hpmem : p ∈ simplex v :=
    T_convex_simplex v (T_vert_mem v i) (T_vert_mem v j) (by linarith) ht0.le (by ring)
  have hcover : simplex v = simplex (Function.update v i p) ∪ simplex (Function.update v j p) :=
    Set.Subset.antisymm (T_cover v hij ht0 ht1)
      (Set.union_subset (T_piece_sub v i hpmem) (T_piece_sub v j hpmem))
  have hnull : volume (simplex (Function.update v i p) ∩ simplex (Function.update v j p)) = 0 :=
    T_overlap v hij ht0.le ht1.le
  set O := Finset.univ.filter (fun k => c < w ⬝ᵥ v k) with hO
  set I := Finset.univ.filter (fun k => w ⬝ᵥ v k < c) with hI
  have hiO : i ∈ O := by simp [hO, hi]
  have hjI : j ∈ I := by simp [hI, hj]
  have hiI : i ∉ I := by simp [hI]; linarith
  have hjO : j ∉ O := by simp [hO]; linarith
  have hOpos : 0 < O.card := Finset.card_pos.2 ⟨i, hiO⟩
  have hIpos : 0 < I.card := Finset.card_pos.2 ⟨j, hjI⟩
  have h1O := T_filter_update v i p (fun x => c < w ⬝ᵥ x) (by simp [hpc])
  have h1I := T_filter_update v i p (fun x => w ⬝ᵥ x < c) (by simp [hpc])
  have h2O := T_filter_update v j p (fun x => c < w ⬝ᵥ x) (by simp [hpc])
  have h2I := T_filter_update v j p (fun x => w ⬝ᵥ x < c) (by simp [hpc])
  have hlt1 : (O.card - 1) * I.card < N := by
    rw [← hN]
    obtain ⟨a, ha⟩ : ∃ a, O.card = a + 1 := ⟨O.card - 1, by omega⟩
    rw [ha, Nat.add_sub_cancel, add_mul, one_mul]
    exact Nat.lt_add_of_pos_right hIpos
  have hlt2 : O.card * (I.card - 1) < N := by
    rw [← hN]
    obtain ⟨a, ha⟩ : ∃ a, I.card = a + 1 := ⟨I.card - 1, by omega⟩
    rw [ha, Nat.add_sub_cancel, mul_add, mul_one]
    exact Nat.lt_add_of_pos_right hOpos
  have T1 := ih _ hlt1 (Function.update v i p) (by
    rw [h1O, h1I, ← hO, ← hI, Finset.erase_eq_of_notMem hiI, Finset.card_erase_of_mem hiO])
  have T2 := ih _ hlt2 (Function.update v j p) (by
    rw [h2O, h2I, ← hO, ← hI, Finset.erase_eq_of_notMem hjO, Finset.card_erase_of_mem hjI])
  rw [hcover, Set.union_inter_distrib_right]
  refine T_tri_union T1 T2 (measure_mono_null ?_ hnull)
  exact Set.inter_subset_inter Set.inter_subset_left Set.inter_subset_left

lemma T_tri_half {d : ℕ} (w : Point d) (c : ℝ) {S : Set (Point d)} (hS : T_Tri S) :
    T_Tri (S ∩ {x | w ⬝ᵥ x ≤ c}) :=
  T_tri_inter (fun v => T_key w c _ v rfl) hS

lemma T_tri_list {d : ℕ} (hs : List (Point d × ℝ)) {S : Set (Point d)} (hS : T_Tri S) :
    T_Tri (S ∩ {x | ∀ q ∈ hs, q.1 ⬝ᵥ x ≤ q.2}) := by
  induction hs generalizing S with
  | nil => simpa using hS
  | cons q hs ih =>
    have e : S ∩ {x | ∀ q' ∈ q :: hs, q'.1 ⬝ᵥ x ≤ q'.2} =
        (S ∩ {x | q.1 ⬝ᵥ x ≤ q.2}) ∩ {x | ∀ q' ∈ hs, q'.1 ⬝ᵥ x ≤ q'.2} := by
      ext x
      simp [and_assoc]
    rw [e]
    exact ih (T_tri_half q.1 q.2 hS)

lemma T_box_sub {d : ℕ} (M : ℝ) (hM : 0 < M) (x : Point d) (hx : ∀ j, -M ≤ x j ∧ x j ≤ M) :
    x ∈ simplex (fun k l => -M + if k = Fin.succ l then 2 * ((d : ℝ) + 1) * M else 0) := by
  set Lg : ℝ := 2 * ((d : ℝ) + 1) * M with hLg
  have hLpos : 0 < Lg := by positivity
  let μ : Fin (d + 1) → ℝ := Fin.cons (1 - ∑ l, (x l + M) / Lg) (fun l => (x l + M) / Lg)
  have hsum : ∑ k, μ k = 1 := by
    rw [Fin.sum_univ_succ]
    simp [μ]
  have hS : ∑ l, (x l + M) / Lg ≤ 1 := by
    rw [← Finset.sum_div, div_le_one hLpos]
    calc ∑ l, (x l + M) ≤ ∑ _l : Fin d, 2 * M :=
          Finset.sum_le_sum (fun l _ => by linarith [(hx l).2])
      _ = (d : ℝ) * (2 * M) := by simp
      _ ≤ Lg := by rw [hLg]; nlinarith
  have hx' := T_mem_of_weights (fun k l => -M + if k = Fin.succ l then Lg else 0) μ
    (fun k => by
      refine Fin.cases ?_ (fun l => ?_) k
      · simp only [μ, Fin.cons_zero]
        linarith
      · simp only [μ, Fin.cons_succ]
        exact div_nonneg (by linarith [(hx l).1]) hLpos.le) hsum
  convert hx' using 1
  ext l
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_add, mul_ite, mul_zero,
    Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true, ← Finset.sum_mul, hsum]
  simp only [μ, Fin.cons_succ]
  field_simp
  ring

lemma T_tri_region {d m : ℕ} (A : Matrix (Fin m) (Fin d) ℝ) (K : Fin m → ℝ) (a b : Point d) :
    T_Tri (region A K a b) := by
  set M : ℝ := 1 + ∑ j, (|a j| + |b j|) with hM
  have hsum0 : 0 ≤ ∑ j, (|a j| + |b j|) :=
    Finset.sum_nonneg (fun j _ => add_nonneg (abs_nonneg _) (abs_nonneg _))
  have hMpos : 0 < M := by linarith
  have hab : ∀ j, |a j| + |b j| ≤ ∑ j, (|a j| + |b j|) := fun j =>
    Finset.single_le_sum (f := fun j => |a j| + |b j|)
      (fun j _ => add_nonneg (abs_nonneg _) (abs_nonneg _)) (Finset.mem_univ j)
  let hs : List (Point d × ℝ) :=
    List.ofFn (fun j : Fin d => ((Pi.single j 1 : Point d), b j)) ++
      (List.ofFn (fun j : Fin d => (-(Pi.single j 1 : Point d), -a j)) ++
        List.ofFn (fun i : Fin m => ((fun j => A i j), K i)))
  have e : region A K a b =
      simplex (fun k l => -M + if k = Fin.succ l then 2 * ((d : ℝ) + 1) * M else 0) ∩
        {x | ∀ q ∈ hs, q.1 ⬝ᵥ x ≤ q.2} := by
    ext x
    constructor
    · rintro ⟨hbox, hA⟩
      refine ⟨T_box_sub M hMpos x (fun j => ⟨?_, ?_⟩), ?_⟩
      · have := hab j
        have := neg_abs_le (a j)
        have := abs_nonneg (b j)
        linarith [(hbox j).1]
      · have := hab j
        have := le_abs_self (b j)
        have := abs_nonneg (a j)
        linarith [(hbox j).2]
      · intro q hq
        simp only [hs, List.mem_append, List.mem_ofFn] at hq
        rcases hq with ⟨j, rfl⟩ | ⟨j, rfl⟩ | ⟨i, rfl⟩
        · simpa using (hbox j).2
        · simpa using (hbox j).1
        · exact hA i
    · rintro ⟨-, hq⟩
      refine ⟨fun j => ⟨?_, ?_⟩, fun i => ?_⟩
      · have := hq (-(Pi.single j 1 : Point d), -a j) (by
          simp only [hs, List.mem_append, List.mem_ofFn]
          exact Or.inr (Or.inl ⟨j, rfl⟩))
        simpa using this
      · have := hq ((Pi.single j 1 : Point d), b j) (by
          simp only [hs, List.mem_append, List.mem_ofFn]
          exact Or.inl ⟨j, rfl⟩)
        simpa using this
      · exact hq ((fun j => A i j), K i) (by
          simp only [hs, List.mem_append, List.mem_ofFn]
          exact Or.inr (Or.inr ⟨i, rfl⟩))
  rw [e]
  exact T_tri_list hs (T_tri_simplex _)

theorem T_exists_triangulation {d m : ℕ} (A : Matrix (Fin m) (Fin d) ℝ) (K : Fin m → ℝ)
    (a b : Point d) :
    ∃ (n : ℕ) (v : Fin n → Vertices d), IsTriangulation (region A K a b) v := by
  obtain ⟨L, hL, hP⟩ := T_tri_region A K a b
  refine ⟨L.length, fun i => L.get i, ?_, ?_⟩
  · rw [hL]
    ext x
    simp only [Set.mem_iUnion, exists_prop]
    constructor
    · rintro ⟨v, hv, hx⟩
      obtain ⟨i, rfl⟩ := List.mem_iff_get.1 hv
      exact ⟨i, hx⟩
    · rintro ⟨i, hx⟩
      exact ⟨L.get i, List.get_mem L i, hx⟩
  · intro i j hij
    rw [List.pairwise_iff_get] at hP
    rcases lt_or_gt_of_ne hij with h | h
    · exact hP i j h
    · rw [Set.inter_comm]
      exact hP j i h

end OMA.S_mo_233960

open MeasureTheory
namespace OMA.S_mo_233960

theorem S_simplex_isCompact {d : ℕ} (v : Vertices d) : IsCompact (simplex v) :=
  (Set.finite_range v).isCompact_convexHull ℝ

theorem S_simplex_measurableSet {d : ℕ} (v : Vertices d) : MeasurableSet (simplex v) :=
  (S_simplex_isCompact v).isClosed.measurableSet

theorem S_volume_eq_sum {d n : ℕ} {P : Set (Point d)} {v : Fin n → Vertices d}
    (h : IsTriangulation P v) :
    volume P = ∑ i, volume (simplex (v i)) := by
  rw [h.1, measure_iUnion₀ _ (fun i => (S_simplex_measurableSet (v i)).nullMeasurableSet),
    tsum_fintype]
  intro i j hij
  exact h.2 i j hij

theorem S_isCompact {d n : ℕ} {P : Set (Point d)} {v : Fin n → Vertices d}
    (h : IsTriangulation P v) : IsCompact P := by
  rw [h.1]
  exact isCompact_iUnion fun i => S_simplex_isCompact (v i)

theorem S_integral_eq_sum {d n : ℕ} {P : Set (Point d)} {v : Fin n → Vertices d}
    (h : IsTriangulation P v) (f : Point d → ℝ) (hf : Continuous f) :
    ∫ x in P, f x = ∑ i, ∫ x in simplex (v i), f x := by
  have hc := S_isCompact h
  rw [h.1] at hc ⊢
  rw [integral_iUnion_ae (fun i => (S_simplex_measurableSet (v i)).nullMeasurableSet)
    (fun i j hij => h.2 i j hij) (hf.continuousOn.integrableOn_compact hc), tsum_fintype]

theorem S_volume_simplex_toReal {d : ℕ} (v : Vertices d) :
    (volume (simplex v)).toReal = simplexVolume v := by
  rw [V_volume_simplex]
  apply ENNReal.toReal_ofReal
  unfold simplexVolume
  positivity

theorem S_main : type_of% @main := by
  refine ⟨?_, ?_⟩
  · intro d m _ _ A K a b hP
    refine ⟨T_exists_triangulation A K a b, ?_⟩
    intro n v hv
    have hvol : (volume (region A K a b)).toReal = ∑ i, simplexVolume (v i) := by
      rw [S_volume_eq_sum hv, ENNReal.toReal_sum]
      · exact Finset.sum_congr rfl fun i _ => S_volume_simplex_toReal (v i)
      · intro i _
        exact (S_simplex_isCompact (v i)).measure_lt_top.ne
    have hpos : 0 < ∑ i, simplexVolume (v i) := by
      rw [← hvol]
      apply ENNReal.toReal_pos
      · exact (MeasureTheory.Measure.measure_pos_of_nonempty_interior _ hP).ne'
      · exact (S_isCompact hv).measure_lt_top.ne
    refine ⟨hpos, hvol, ?_, ?_⟩
    · intro j
      rw [S_integral_eq_sum hv _ (continuous_apply j)]
      simp_rw [M_integral_coord, S_volume_simplex_toReal]
      rw [← Finset.sum_div, div_div, mul_comm ((d : ℝ) + 1)]
    · intro j k
      rw [S_integral_eq_sum hv (fun x => x j * x k)
        ((continuous_apply j).mul (continuous_apply k))]
      simp_rw [M_integral_coord_mul, S_volume_simplex_toReal]
      rw [← Finset.sum_div, div_div]
      congr 1
      ring
  · intro d r _ _ _
    exact B_orderRegion_volume d r

end OMA.S_mo_233960

theorem OMA.solution : type_of% @OMA.S_mo_233960.main := OMA.S_mo_233960.S_main
