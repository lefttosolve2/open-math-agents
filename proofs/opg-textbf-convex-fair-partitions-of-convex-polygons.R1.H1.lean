-- Credit: @longvvy
import OMAReductions.R_opg_textbf_convex_fair_partitions_of_convex_polygons_R1
import Mathlib

open MeasureTheory OMA.S_opg_textbf_convex_fair_partitions_of_convex_polygons

namespace CFP

/-- Rotation about c by angle θ, written exactly as in the reduction file. -/
noncomputable def rot (c : Plane) (θ : ℝ) (x : Plane) : Plane :=
  c + WithLp.toLp 2 ![Real.cos θ * (x - c) 0 - Real.sin θ * (x - c) 1,
    Real.sin θ * (x - c) 0 + Real.cos θ * (x - c) 1]

/-- Closed half-plane through c with inner normal w (w = 0 gives the whole plane). -/
def halfPlane (c w : Plane) : Set Plane := {x | 0 ≤ inner ℝ (x - c) w}

theorem para_tiling (c u v : Plane) (huv : LinearIndependent ℝ ![u, v]) (n : ℕ) (hn : 1 ≤ n) :
    ∃ (F : Set Plane) (g : Fin n → (Plane ≃ᵃⁱ[ℝ] Plane)),
      IsCompact F ∧ Convex ℝ F ∧
      (⋃ i, g i '' F) =
        {p | ∃ s t : ℝ, 0 ≤ s ∧ s ≤ 1 ∧ 0 ≤ t ∧ t ≤ 1 ∧ p = c + s • u + t • v} ∧
      ∀ i j, i ≠ j → Disjoint (interior (g i '' F)) (interior (g j '' F)) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hcard : Fintype.card (Fin 2) = Module.finrank ℝ Plane := by simp
  obtain ⟨σ, hσu, hσv⟩ : ∃ σ : Plane →ₗ[ℝ] ℝ, σ u = 1 ∧ σ v = 0 := by
    let b := basisOfLinearIndependentOfCardEqFinrank huv hcard
    have hb0 : b 0 = u := by simp [b]
    have hb1 : b 1 = v := by simp [b]
    refine ⟨b.coord 0, ?_, ?_⟩
    · rw [← hb0]; simp
    · rw [← hb1]; simp
  have hσ : ∀ s t : ℝ, σ (c + s • u + t • v) = σ c + s := by
    intro s t; simp [map_add, map_smul, hσu, hσv]
  have hgF : ∀ i : Fin n,
      (AffineIsometryEquiv.constVAdd ℝ Plane ((((i : ℕ) : ℝ) / n) • u)) ''
        {p | ∃ s t : ℝ, 0 ≤ s ∧ s ≤ 1 / n ∧ 0 ≤ t ∧ t ≤ 1 ∧ p = c + s • u + t • v} =
      {p | ∃ s t : ℝ, ((i : ℕ) : ℝ) / n ≤ s ∧ s ≤ (((i : ℕ) : ℝ) + 1) / n ∧ 0 ≤ t ∧ t ≤ 1 ∧
        p = c + s • u + t • v} := by
    intro i; ext p; constructor
    · rintro ⟨q, ⟨s, t, hs0, hs1, ht0, ht1, rfl⟩, rfl⟩
      refine ⟨((i : ℕ) : ℝ) / n + s, t, by linarith, ?_, ht0, ht1, ?_⟩
      · rw [add_div]; linarith
      · simp only [AffineIsometryEquiv.coe_constVAdd, vadd_eq_add]
        module
    · rintro ⟨s, t, hs0, hs1, ht0, ht1, rfl⟩
      refine ⟨c + (s - ((i : ℕ) : ℝ) / n) • u + t • v,
        ⟨s - ((i : ℕ) : ℝ) / n, t, by linarith, ?_, ht0, ht1, rfl⟩, ?_⟩
      · rw [add_div] at hs1; linarith
      · simp only [AffineIsometryEquiv.coe_constVAdd, vadd_eq_add]
        module
  refine ⟨{p | ∃ s t : ℝ, 0 ≤ s ∧ s ≤ 1 / n ∧ 0 ≤ t ∧ t ≤ 1 ∧ p = c + s • u + t • v},
    fun i => AffineIsometryEquiv.constVAdd ℝ Plane ((((i : ℕ) : ℝ) / n) • u), ?_, ?_, ?_, ?_⟩
  · have hFeq : {p | ∃ s t : ℝ, 0 ≤ s ∧ s ≤ 1 / n ∧ 0 ≤ t ∧ t ≤ 1 ∧ p = c + s • u + t • v} =
        (fun q : ℝ × ℝ => c + q.1 • u + q.2 • v) '' (Set.Icc 0 (1 / (n : ℝ)) ×ˢ Set.Icc 0 1) := by
      ext p; constructor
      · rintro ⟨s, t, h1, h2, h3, h4, rfl⟩; exact ⟨(s, t), ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩, rfl⟩
      · rintro ⟨⟨s, t⟩, ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩, rfl⟩; exact ⟨s, t, h1, h2, h3, h4, rfl⟩
    rw [hFeq]
    exact (isCompact_Icc.prod isCompact_Icc).image (by fun_prop)
  · rintro x ⟨s1, t1, h1, h2, h3, h4, rfl⟩ y ⟨s2, t2, h5, h6, h7, h8, rfl⟩ a b ha hb hab
    refine ⟨a * s1 + b * s2, a * t1 + b * t2, by positivity, ?_, by positivity, ?_, ?_⟩
    · nlinarith
    · nlinarith
    · obtain rfl : b = 1 - a := by linarith
      module
  · ext p
    simp only [Set.mem_iUnion, hgF, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨i, s, t, hs0, hs1, ht0, ht1, rfl⟩
      have hi : ((i : ℕ) : ℝ) + 1 ≤ n := by exact_mod_cast i.isLt
      refine ⟨s, t, le_trans (by positivity) hs0, hs1.trans ?_, ht0, ht1, rfl⟩
      rw [div_le_one hn']; exact hi
    · rintro ⟨s, t, hs0, hs1, ht0, ht1, rfl⟩
      obtain ⟨k, hk1, hk2, hkn⟩ : ∃ k : ℕ, (k : ℝ) ≤ s * n ∧ s * n ≤ k + 1 ∧ k < n := by
        rcases lt_or_eq_of_le hs1 with h | h
        · refine ⟨⌊s * n⌋₊, Nat.floor_le (by positivity), (Nat.lt_floor_add_one _).le, ?_⟩
          have : s * n < n := by nlinarith
          exact (Nat.floor_lt (by positivity)).2 this
        · subst h
          refine ⟨n - 1, ?_, ?_, by omega⟩ <;> push_cast [Nat.cast_sub hn] <;> linarith
      refine ⟨⟨k, hkn⟩, s, t, ?_, ?_, ht0, ht1, rfl⟩
      · show (k : ℝ) / n ≤ s
        rw [div_le_iff₀ hn']; exact hk1
      · show s ≤ ((k : ℝ) + 1) / n
        rw [le_div_iff₀ hn']; exact hk2
  · intro i j hij
    have hopen : IsOpenMap σ := σ.isOpenMap_of_finiteDimensional (fun r => ⟨r • u, by simp [hσu]⟩)
    have hcont : Continuous σ := σ.continuous_of_finiteDimensional
    have key : ∀ i : Fin n,
        interior ((AffineIsometryEquiv.constVAdd ℝ Plane ((((i : ℕ) : ℝ) / n) • u)) ''
          {p | ∃ s t : ℝ, 0 ≤ s ∧ s ≤ 1 / n ∧ 0 ≤ t ∧ t ≤ 1 ∧ p = c + s • u + t • v}) ⊆
        σ ⁻¹' Set.Ioo (σ c + ((i : ℕ) : ℝ) / n) (σ c + (((i : ℕ) : ℝ) + 1) / n) := by
      intro i
      rw [← interior_Icc, hopen.preimage_interior_eq_interior_preimage hcont]
      apply interior_mono
      rw [hgF]
      rintro p ⟨s, t, h1, h2, -, -, rfl⟩
      simp only [Set.mem_preimage, hσ, Set.mem_Icc]
      constructor <;> linarith
    rw [Set.disjoint_left]
    intro p hpi hpj
    have h1 := key i hpi
    have h2 := key j hpj
    simp only [Set.mem_preimage, Set.mem_Ioo] at h1 h2
    rcases lt_or_gt_of_ne hij with h | h
    · have h' : (i : ℕ) + 1 ≤ j := h
      have h'' : ((i : ℕ) : ℝ) + 1 ≤ ((j : ℕ) : ℝ) := by exact_mod_cast h'
      have : (((i : ℕ) : ℝ) + 1) / n ≤ ((j : ℕ) : ℝ) / n := by gcongr
      linarith
    · have h' : (j : ℕ) + 1 ≤ i := h
      have h'' : ((j : ℕ) : ℝ) + 1 ≤ ((i : ℕ) : ℝ) := by exact_mod_cast h'
      have : (((j : ℕ) : ℝ) + 1) / n ≤ ((i : ℕ) : ℝ) / n := by gcongr
      linarith

/-- A line segment parametrised by `lineMap` over a bounded parameter set has finite length. -/
lemma hH1_lineMap_image_ne_top (a b : Plane) {B : Set ℝ} (hB : Bornology.IsBounded B) :
    μH[1] ((AffineMap.lineMap a b : ℝ → Plane) '' B) ≠ ⊤ := by
  have hL : LipschitzWith (nndist a b) (AffineMap.lineMap a b : ℝ → Plane) :=
    LipschitzWith.of_dist_le_mul fun x y => by rw [dist_lineMap_lineMap, coe_nndist, mul_comm]
  refine ne_top_of_le_ne_top ?_ (hL.hausdorffMeasure_image_le zero_le_one B)
  rw [hausdorffMeasure_real, ENNReal.rpow_one]
  exact ENNReal.mul_ne_top ENNReal.coe_ne_top hB.measure_lt_top.ne

lemma hH1_segment_ne_top (a b : Plane) : μH[1] (segment ℝ a b) ≠ ⊤ := by
  rw [segment_eq_image_lineMap]
  exact hH1_lineMap_image_ne_top a b (Metric.isBounded_Icc 0 1)

lemma bounded_preimage_lineMap (a b : Plane) (hab : a ≠ b) {A : Set Plane}
    (hA : Bornology.IsBounded A) :
    Bornology.IsBounded ((AffineMap.lineMap a b : ℝ → Plane) ⁻¹' A) := by
  have hpos : 0 < dist a b := dist_pos.2 hab
  have : AntilipschitzWith (nndist a b)⁻¹ (AffineMap.lineMap a b : ℝ → Plane) := by
    refine AntilipschitzWith.of_le_mul_dist fun x y => ?_
    rw [dist_lineMap_lineMap, NNReal.coe_inv, coe_nndist, inv_mul_eq_div, mul_div_assoc,
      div_self hpos.ne', mul_one]
  exact this.isBounded_preimage hA

lemma frontier_convexHull_subset (S : Finset Plane) :
    frontier (convexHull ℝ (S : Set Plane)) ⊆
      ⋃ a ∈ (S : Set Plane), ⋃ b ∈ (S : Set Plane), segment ℝ a b := by
  intro x hx
  have hclosed : IsClosed (convexHull ℝ (S : Set Plane)) :=
    S.finite_toSet.isClosed_convexHull ℝ
  have hxS : x ∈ convexHull ℝ (S : Set Plane) := hclosed.closure_eq ▸ frontier_subset_closure hx
  have hxi : x ∉ interior (convexHull ℝ (S : Set Plane)) := fun h => hx.2 h
  obtain ⟨ι, _, z, w, hzS, hind, hwpos, hw1, hxw⟩ := eq_pos_convex_span_of_mem_convexHull hxS
  have hfr : Module.finrank ℝ Plane = 2 := by simp
  have hle : Fintype.card ι ≤ 3 := by
    have h1 := hind.card_le_finrank_succ
    have h2 := Submodule.finrank_le (vectorSpan ℝ (Set.range z))
    omega
  by_cases h3 : Fintype.card ι = 3
  · exfalso
    have hspan : affineSpan ℝ (Set.range z) = ⊤ :=
      hind.affineSpan_eq_top_iff_card_eq_finrank_add_one.2 (by rw [hfr]; exact h3)
    let bb : AffineBasis ι ℝ Plane := ⟨z, hind, hspan⟩
    have hbb : (bb : ι → Plane) = z := rfl
    apply hxi
    have hsub : interior (convexHull ℝ (Set.range bb)) ⊆ interior (convexHull ℝ (S : Set Plane)) :=
      interior_mono (convexHull_mono (hbb ▸ hzS))
    apply hsub
    rw [AffineBasis.interior_convexHull]
    intro i
    have hx' : x = Finset.univ.affineCombination ℝ bb w := by
      rw [Finset.affineCombination_eq_linear_combination _ _ _ hw1, hbb, hxw]
    rw [hx', bb.coord_apply_combination_of_mem (Finset.mem_univ i) hw1]
    exact hwpos i
  · have hle2 : Fintype.card ι ≤ 2 := by omega
    have hxc : x ∈ convexHull ℝ (Set.range z) := by
      rw [← hxw]
      exact (convex_convexHull ℝ _).sum_mem (fun i _ => (hwpos i).le) hw1
        (fun i _ => subset_convexHull ℝ _ ⟨i, rfl⟩)
    have hrange : Set.range z = ((Finset.univ.image z : Finset Plane) : Set Plane) := by simp
    have hcard : (Finset.univ.image z).card ≤ 2 :=
      Finset.card_image_le.trans (by simpa using hle2)
    have hne : (Finset.univ.image z).Nonempty := by
      by_contra hcon
      rw [Finset.not_nonempty_iff_eq_empty, Finset.image_eq_empty] at hcon
      rw [hcon, Finset.sum_empty] at hw1
      exact zero_ne_one hw1
    have hmem : ∀ a ∈ Finset.univ.image z, a ∈ (S : Set Plane) := by
      intro a ha
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 ha
      exact hzS ⟨i, rfl⟩
    rw [hrange] at hxc
    have hpos := Finset.card_pos.2 hne
    rcases (by omega : (Finset.univ.image z).card = 1 ∨ (Finset.univ.image z).card = 2) with h | h
    · obtain ⟨a, ha⟩ := Finset.card_eq_one.1 h
      rw [ha, Finset.coe_singleton, convexHull_singleton, Set.mem_singleton_iff] at hxc
      have haS : a ∈ (S : Set Plane) := hmem a (by rw [ha]; exact Finset.mem_singleton_self a)
      subst hxc
      exact Set.mem_iUnion₂.2 ⟨x, haS, Set.mem_iUnion₂.2 ⟨x, haS, left_mem_segment ℝ x x⟩⟩
    · obtain ⟨a, b, -, hab⟩ := Finset.card_eq_two.1 h
      rw [hab, Finset.coe_pair, convexHull_pair] at hxc
      have haS : a ∈ (S : Set Plane) := hmem a (by rw [hab]; simp)
      have hbS : b ∈ (S : Set Plane) := hmem b (by rw [hab]; simp)
      exact Set.mem_iUnion₂.2 ⟨a, haS, Set.mem_iUnion₂.2 ⟨b, hbS, hxc⟩⟩

theorem perimeter_convexHull_ne_top (S : Finset Plane) :
    perimeter (convexHull ℝ (S : Set Plane)) ≠ ⊤ := by
  unfold perimeter
  refine ne_top_of_le_ne_top ?_ (measure_mono (frontier_convexHull_subset S))
  exact (measure_biUnion_lt_top S.finite_toSet fun a _ =>
    measure_biUnion_lt_top S.finite_toSet fun b _ => (hH1_segment_ne_top a b).lt_top).ne

lemma hH1_bdd_inter_line_ne_top (A : Set Plane) (hA : Bornology.IsBounded A) (c w : Plane)
    (hw : w ≠ 0) : μH[1] (A ∩ {x | (0 : ℝ) = inner ℝ (x - c) w}) ≠ ⊤ := by
  set v : Plane := WithLp.toLp 2 ![-(w 1), w 0] with hv
  have hD : w 0 ^ 2 + w 1 ^ 2 ≠ 0 := by
    intro h
    have h0 : w 0 = 0 := by nlinarith [sq_nonneg (w 0), sq_nonneg (w 1)]
    have h1 : w 1 = 0 := by nlinarith [sq_nonneg (w 0), sq_nonneg (w 1)]
    apply hw
    ext i; fin_cases i
    · simpa using h0
    · simpa using h1
  have hv0 : c ≠ c + v := by
    intro h
    have hv' : v = 0 := by
      have := congrArg (fun y => y - c) h
      simpa using this.symm
    apply hD
    have e0 := congrArg (fun y : Plane => y 0) hv'
    have e1 := congrArg (fun y : Plane => y 1) hv'
    simp [v] at e0 e1
    rw [e0, e1]; ring
  have hsub : A ∩ {x | (0 : ℝ) = inner ℝ (x - c) w} ⊆
      (AffineMap.lineMap c (c + v) : ℝ → Plane) '' ((AffineMap.lineMap c (c + v) : ℝ → Plane) ⁻¹' A) := by
    rintro x ⟨hxA, hx⟩
    obtain ⟨y, rfl⟩ : ∃ y, x = c + y := ⟨x - c, by abel⟩
    simp only [Set.mem_ofPred_eq, add_sub_cancel_left] at hx
    simp [PiLp.inner_apply, Fin.sum_univ_two] at hx
    obtain ⟨t, ht⟩ : ∃ t : ℝ, t * (w 0 ^ 2 + w 1 ^ 2) = y 1 * w 0 - y 0 * w 1 :=
      ⟨_, div_mul_cancel₀ _ hD⟩
    have key0 : t * (-(w 1)) = y 0 := by
      apply mul_right_cancel₀ hD
      linear_combination (-(w 1)) * ht + (w 0) * hx
    have key1 : t * w 0 = y 1 := by
      apply mul_right_cancel₀ hD
      linear_combination (w 0) * ht + (w 1) * hx
    have heq : (AffineMap.lineMap c (c + v) : ℝ → Plane) t = c + y := by
      rw [AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add, add_sub_cancel_left, add_comm]
      congr 1
      ext i; fin_cases i
      · simp [v]; linarith [key0]
      · simp [v]; linarith [key1]
    exact ⟨t, by rwa [Set.mem_preimage, heq], heq⟩
  exact ne_top_of_le_ne_top (hH1_lineMap_image_ne_top _ _ (bounded_preimage_lineMap _ _ hv0 hA))
    (measure_mono hsub)

theorem perimeter_inter_halfPlane_ne_top (K : Set Plane) (hK : Bornology.IsBounded K)
    (hKp : perimeter K ≠ ⊤) (c w : Plane) : perimeter (K ∩ halfPlane c w) ≠ ⊤ := by
  by_cases hw : w = 0
  · subst hw
    have : halfPlane c 0 = Set.univ := by ext x; simp [halfPlane]
    rwa [this, Set.inter_univ]
  · unfold perimeter at hKp ⊢
    have hsub : frontier (K ∩ halfPlane c w) ⊆
        frontier K ∪ (closure K ∩ {x | (0 : ℝ) = inner ℝ (x - c) w}) := by
      refine (frontier_inter_subset _ _).trans
        (Set.union_subset_union Set.inter_subset_left (Set.inter_subset_inter_right _ ?_))
      exact frontier_le_subset_eq (f := fun _ : Plane => (0 : ℝ)) continuous_const (by fun_prop)
    refine ne_top_of_le_ne_top ?_ (measure_mono hsub)
    refine ne_top_of_le_ne_top ?_ (measure_union_le _ _)
    exact ENNReal.add_ne_top.2 ⟨hKp, hH1_bdd_inter_line_ne_top _ hK.closure c w hw⟩

section Two
open Filter Topology Set

/-! ### Linear functionals in direction `θ` -/

noncomputable def ell (θ : ℝ) (x : Plane) : ℝ := Real.cos θ * x 0 + Real.sin θ * x 1

noncomputable def dir (θ : ℝ) : Plane := WithLp.toLp 2 ![Real.cos θ, Real.sin θ]

lemma ell_add_smul_dir (θ s : ℝ) (x : Plane) : ell θ (x + s • dir θ) = ell θ x + s := by
  simp only [ell, dir, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  simp
  linear_combination s * Real.cos_sq_add_sin_sq θ

lemma norm_dir (θ : ℝ) : ‖dir θ‖ = 1 := by
  rw [EuclideanSpace.norm_eq]
  simp [dir, Fin.sum_univ_two]

lemma ell_continuous (θ : ℝ) : Continuous (ell θ) := by
  unfold ell; fun_prop

lemma ell_combo (θ a b : ℝ) (x y : Plane) :
    ell θ (a • x + b • y) = a * ell θ x + b * ell θ y := by
  simp only [ell, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  ring

lemma ell_add_pi (θ : ℝ) (x : Plane) : ell (θ + Real.pi) x = - ell θ x := by
  simp only [ell, Real.cos_add_pi, Real.sin_add_pi]
  ring

lemma abs_ell_le (θ : ℝ) (x : Plane) : |ell θ x| ≤ 2 * ‖x‖ := by
  have hn : ‖x‖ = √(x 0 ^ 2 + x 1 ^ 2) := by
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_two, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs,
      sq_abs]
  have h0 : |x 0| ≤ ‖x‖ := by
    rw [hn]; exact Real.abs_le_sqrt (by nlinarith [sq_nonneg (x 1)])
  have h1 : |x 1| ≤ ‖x‖ := by
    rw [hn]; exact Real.abs_le_sqrt (by nlinarith [sq_nonneg (x 0)])
  unfold ell
  calc |Real.cos θ * x 0 + Real.sin θ * x 1| ≤ |Real.cos θ * x 0| + |Real.sin θ * x 1| :=
        abs_add_le _ _
    _ = |Real.cos θ| * |x 0| + |Real.sin θ| * |x 1| := by rw [abs_mul, abs_mul]
    _ ≤ 1 * |x 0| + 1 * |x 1| := by
        gcongr
        · exact Real.abs_cos_le_one θ
        · exact Real.abs_sin_le_one θ
    _ ≤ 2 * ‖x‖ := by linarith

lemma convex_le (θ t : ℝ) : Convex ℝ {x : Plane | ell θ x ≤ t} := by
  intro x hx y hy a b ha hb hab
  simp only [mem_ofPred_eq, ell_combo] at *
  calc a * ell θ x + b * ell θ y ≤ a * t + b * t := by gcongr
    _ = t := by rw [← add_mul, hab, one_mul]

lemma convex_ge (θ t : ℝ) : Convex ℝ {x : Plane | t ≤ ell θ x} := by
  intro x hx y hy a b ha hb hab
  simp only [mem_ofPred_eq, ell_combo] at *
  calc t = a * t + b * t := by rw [← add_mul, hab, one_mul]
    _ ≤ a * ell θ x + b * ell θ y := by gcongr

lemma isClosed_le' (θ t : ℝ) : IsClosed {x : Plane | ell θ x ≤ t} :=
  isClosed_le (ell_continuous θ) continuous_const

lemma isClosed_ge' (θ t : ℝ) : IsClosed {x : Plane | t ≤ ell θ x} :=
  isClosed_le continuous_const (ell_continuous θ)

lemma interior_le_subset (θ t : ℝ) : interior {x : Plane | ell θ x ≤ t} ⊆ {x | ell θ x < t} := by
  intro x hx
  have hx' : x ∈ {x : Plane | ell θ x ≤ t} := interior_subset hx
  rcases lt_or_eq_of_le (show ell θ x ≤ t from hx') with h | h
  · exact h
  · exfalso
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 isOpen_interior x hx
    have hy : x + (ε / 2) • dir θ ∈ Metric.ball x ε := by
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, norm_dir,
        Real.norm_eq_abs, abs_of_pos (by linarith)]
      linarith
    have := interior_subset (hball hy)
    simp only [mem_ofPred_eq, ell_add_smul_dir] at this
    linarith

lemma interior_ge_subset (θ t : ℝ) : interior {x : Plane | t ≤ ell θ x} ⊆ {x | t < ell θ x} := by
  intro x hx
  have hx' : x ∈ {x : Plane | t ≤ ell θ x} := interior_subset hx
  rcases lt_or_eq_of_le (show t ≤ ell θ x from hx') with h | h
  · exact h
  · exfalso
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 isOpen_interior x hx
    have hy : x + (-(ε / 2)) • dir θ ∈ Metric.ball x ε := by
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, norm_dir,
        Real.norm_eq_abs, abs_neg, abs_of_pos (by linarith)]
      linarith
    have := interior_subset (hball hy)
    simp only [mem_ofPred_eq, ell_add_smul_dir] at this
    linarith

lemma interior_le_eq (θ t : ℝ) : interior {x : Plane | ell θ x ≤ t} = {x | ell θ x < t} := by
  refine (interior_le_subset θ t).antisymm (interior_maximal
    (fun x (hx : ell θ x < t) => show ell θ x ≤ t from le_of_lt hx) ?_)
  exact isOpen_lt (ell_continuous θ) continuous_const

lemma interior_ge_eq (θ t : ℝ) : interior {x : Plane | t ≤ ell θ x} = {x | t < ell θ x} := by
  refine (interior_ge_subset θ t).antisymm (interior_maximal
    (fun x (hx : t < ell θ x) => show t ≤ ell θ x from le_of_lt hx) ?_)
  exact isOpen_lt continuous_const (ell_continuous θ)

lemma volume_line (θ t : ℝ) : volume {x : Plane | ell θ x = t} = 0 := by
  refine measure_mono_null ?_ (Convex.addHaar_frontier volume (convex_le θ t))
  intro x hx
  rw [frontier, (isClosed_le' θ t).closure_eq]
  refine ⟨le_of_eq hx, fun h => ?_⟩
  have := interior_le_subset θ t h
  simp only [mem_ofPred_eq] at this hx
  linarith

/-! ### Continuity of slab measures -/

lemma tendsto_slab (ν : Measure Plane) (B : Set Plane) (hB : MeasurableSet B) (hνB : ν B ≠ ⊤)
    (θ0 t0 : ℝ) (hline : ν {x | ell θ0 x = t0} = 0) :
    Tendsto (fun p : ℝ × ℝ => ν (B ∩ {x | ell p.1 x ≤ p.2})) (𝓝 (θ0, t0))
        (𝓝 (ν (B ∩ {x | ell θ0 x ≤ t0}))) ∧
    Tendsto (fun p : ℝ × ℝ => ν (B ∩ {x | ell p.1 x < p.2})) (𝓝 (θ0, t0))
        (𝓝 (ν (B ∩ {x | ell θ0 x < t0}))) := by
  have hev : ∀ x, ell θ0 x ≠ t0 → ∀ᶠ p : ℝ × ℝ in 𝓝 (θ0, t0),
      (ell p.1 x < p.2 ↔ ell θ0 x < t0) ∧ (ell p.1 x ≤ p.2 ↔ ell θ0 x ≤ t0) := by
    intro x hx
    have hc : Continuous (fun p : ℝ × ℝ => ell p.1 x) := by unfold ell; fun_prop
    rcases lt_or_gt_of_ne hx with h | h
    · have := hc.continuousAt.eventually_lt continuous_snd.continuousAt
        (show ell (θ0, t0).1 x < (θ0, t0).2 from h)
      filter_upwards [this] with p hp
      exact ⟨⟨fun _ => h, fun _ => hp⟩, ⟨fun _ => h.le, fun _ => hp.le⟩⟩
    · have := continuous_snd.continuousAt.eventually_lt hc.continuousAt
        (show (θ0, t0).2 < ell (θ0, t0).1 x from h)
      filter_upwards [this] with p hp
      refine ⟨⟨fun h' => absurd h' (not_lt.2 hp.le), fun h' => absurd h' (not_lt.2 h.le)⟩,
        ⟨fun h' => absurd h' (not_le.2 hp), fun h' => absurd h' (not_le.2 h)⟩⟩
  have hae : ∀ᵐ x ∂ν, ell θ0 x ≠ t0 := by
    rw [ae_iff]
    simpa using hline
  have hmle : ∀ θ t, MeasurableSet {x : Plane | ell θ x ≤ t} := fun θ t =>
    measurableSet_le (ell_continuous θ).measurable measurable_const
  have hmlt : ∀ θ t, MeasurableSet {x : Plane | ell θ x < t} := fun θ t =>
    measurableSet_lt (ell_continuous θ).measurable measurable_const
  constructor
  · refine tendsto_measure_of_ae_tendsto_indicator (𝓝 (θ0, t0)) (hB.inter (hmle θ0 t0))
      (fun p => hB.inter (hmle p.1 p.2)) hB hνB
      (Eventually.of_forall fun p => inter_subset_left) ?_
    filter_upwards [hae] with x hx
    filter_upwards [hev x hx] with p hp
    simp only [mem_inter_iff, mem_ofPred_eq, hp.2]
  · refine tendsto_measure_of_ae_tendsto_indicator (𝓝 (θ0, t0)) (hB.inter (hmlt θ0 t0))
      (fun p => hB.inter (hmlt p.1 p.2)) hB hνB
      (Eventually.of_forall fun p => inter_subset_left) ?_
    filter_upwards [hae] with x hx
    filter_upwards [hev x hx] with p hp
    simp only [mem_inter_iff, mem_ofPred_eq, hp.1]

/-! ### Area bisection -/

lemma exists_interior_of_pos {K : Set Plane} (hK : IsCompact K) (hKc : Convex ℝ K)
    {S : Set Plane} (h : 0 < volume (K ∩ S)) : (interior K ∩ S).Nonempty := by
  by_contra hne
  rw [Set.not_nonempty_iff_eq_empty] at hne
  have hsub : K ∩ S ⊆ frontier K := by
    rintro x ⟨hxK, hxS⟩
    rw [frontier, hK.isClosed.closure_eq]
    refine ⟨hxK, fun hxi => ?_⟩
    have : x ∈ interior K ∩ S := ⟨hxi, hxS⟩
    rw [hne] at this
    exact this
  have := measure_mono_null hsub (Convex.addHaar_frontier volume hKc)
  rw [this] at h
  exact lt_irrefl 0 h

lemma exists_interior_ell_eq {K : Set Plane} (hKc : Convex ℝ K) {a b : Plane}
    (ha : a ∈ interior K) (hb : b ∈ interior K) {θ s : ℝ} (has : ell θ a < s)
    (hsb : s < ell θ b) : ∃ z ∈ interior K, ell θ z = s := by
  have hd : 0 < ell θ b - ell θ a := by linarith
  set r := (s - ell θ a) / (ell θ b - ell θ a) with hr
  have hr0 : 0 ≤ r := div_nonneg (by linarith) hd.le
  have hr1 : r ≤ 1 := (div_le_one hd).2 (by linarith)
  refine ⟨(1 - r) • a + r • b, hKc.interior ha hb (by linarith) hr0 (by ring), ?_⟩
  rw [ell_combo]
  have : (1 - r) * ell θ a + r * ell θ b = ell θ a + r * (ell θ b - ell θ a) := by ring
  rw [this, hr, div_mul_cancel₀ _ hd.ne']
  ring

lemma vol_lt_eq_le (K : Set Plane) (θ t : ℝ) :
    volume (K ∩ {x | ell θ x < t}) = volume (K ∩ {x | ell θ x ≤ t}) := by
  refine le_antisymm (measure_mono (inter_subset_inter_right _
    fun x (hx : ell θ x < t) => show ell θ x ≤ t from le_of_lt hx)) ?_
  calc volume (K ∩ {x | ell θ x ≤ t})
      ≤ volume ((K ∩ {x | ell θ x < t}) ∪ {x | ell θ x = t}) := by
        refine measure_mono fun x ⟨hxK, hx⟩ => ?_
        rcases lt_or_eq_of_le (show ell θ x ≤ t from hx) with h | h
        · exact Or.inl ⟨hxK, h⟩
        · exact Or.inr h
    _ ≤ volume (K ∩ {x | ell θ x < t}) + volume {x : Plane | ell θ x = t} :=
        measure_union_le _ _
    _ = volume (K ∩ {x | ell θ x < t}) := by rw [volume_line, add_zero]

lemma vol_gt_eq_ge (K : Set Plane) (θ t : ℝ) :
    volume (K ∩ {x | t < ell θ x}) = volume (K ∩ {x | t ≤ ell θ x}) := by
  refine le_antisymm (measure_mono (inter_subset_inter_right _
    fun x (hx : t < ell θ x) => show t ≤ ell θ x from le_of_lt hx)) ?_
  calc volume (K ∩ {x | t ≤ ell θ x})
      ≤ volume ((K ∩ {x | t < ell θ x}) ∪ {x | ell θ x = t}) := by
        refine measure_mono fun x ⟨hxK, hx⟩ => ?_
        rcases lt_or_eq_of_le (show t ≤ ell θ x from hx) with h | h
        · exact Or.inl ⟨hxK, h⟩
        · exact Or.inr h.symm
    _ ≤ volume (K ∩ {x | t < ell θ x}) + volume {x : Plane | ell θ x = t} :=
        measure_union_le _ _
    _ = volume (K ∩ {x | t < ell θ x}) := by rw [volume_line, add_zero]

lemma vol_split (ν : Measure Plane) (K : Set Plane) (θ t : ℝ) :
    ν (K ∩ {x | ell θ x ≤ t}) + ν (K ∩ {x | t < ell θ x}) = ν K := by
  have h := measure_inter_add_sdiff (μ := ν) K
    (measurableSet_le (ell_continuous θ).measurable measurable_const : MeasurableSet
      {x : Plane | ell θ x ≤ t})
  convert h using 3
  ext x
  simp [not_le]

lemma vol_split' (ν : Measure Plane) (K : Set Plane) (θ t : ℝ) :
    ν (K ∩ {x | ell θ x < t}) + ν (K ∩ {x | t ≤ ell θ x}) = ν K := by
  have h := measure_inter_add_sdiff (μ := ν) K
    (measurableSet_lt (ell_continuous θ).measurable measurable_const : MeasurableSet
      {x : Plane | ell θ x < t})
  convert h using 3
  ext x
  simp [not_lt]


/-! ### Bisection function -/

noncomputable def V (K : Set Plane) (θ t : ℝ) : ℝ := (volume (K ∩ {x | ell θ x ≤ t})).toReal

lemma vol_ne_top {K : Set Plane} (hK : IsCompact K) (S : Set Plane) : volume (K ∩ S) ≠ ⊤ :=
  ne_top_of_le_ne_top hK.measure_lt_top.ne (measure_mono inter_subset_left)

lemma V_mono {K : Set Plane} (hK : IsCompact K) (θ : ℝ) {t1 t2 : ℝ} (h : t1 ≤ t2) :
    V K θ t1 ≤ V K θ t2 :=
  ENNReal.toReal_mono (vol_ne_top hK _) (measure_mono (inter_subset_inter_right _
    fun x (hx : ell θ x ≤ t1) => show ell θ x ≤ t2 from hx.trans h))

lemma V_continuous {K : Set Plane} (hK : IsCompact K) :
    Continuous (fun p : ℝ × ℝ => V K p.1 p.2) := by
  rw [continuous_iff_continuousAt]
  rintro ⟨θ0, t0⟩
  have h := (tendsto_slab volume K hK.isClosed.measurableSet hK.measure_lt_top.ne θ0 t0
    (volume_line θ0 t0)).1
  exact (ENNReal.tendsto_toReal (vol_ne_top hK _)).comp h

lemma vol_ge_toReal {K : Set Plane} (hK : IsCompact K) (θ t : ℝ) :
    (volume (K ∩ {x | t ≤ ell θ x})).toReal = (volume K).toReal - V K θ t := by
  have h := vol_split' volume K θ t
  rw [vol_lt_eq_le] at h
  have h2 := congrArg ENNReal.toReal h
  rw [ENNReal.toReal_add (vol_ne_top hK _) (vol_ne_top hK _)] at h2
  unfold V
  linarith

lemma vol_pos_of_interior {K : Set Plane} (hKi : (interior K).Nonempty) : 0 < volume K :=
  lt_of_lt_of_le (isOpen_interior.measure_pos volume hKi) (measure_mono interior_subset)

lemma V_strict {K : Set Plane} (hK : IsCompact K) (hKc : Convex ℝ K) (θ : ℝ) {t1 t2 : ℝ}
    (h12 : t1 < t2) (h1 : 0 < V K θ t1) (h2 : V K θ t2 < (volume K).toReal) :
    V K θ t1 < V K θ t2 := by
  have ha : 0 < volume (K ∩ {x | ell θ x ≤ t1}) := (ENNReal.toReal_pos_iff.1 h1).1
  obtain ⟨a, haK, hat⟩ := exists_interior_of_pos hK hKc ha
  have hb : 0 < volume (K ∩ {x | t2 < ell θ x}) := by
    rw [vol_gt_eq_ge]
    have := vol_ge_toReal hK θ t2
    have hpos : 0 < (volume (K ∩ {x | t2 ≤ ell θ x})).toReal := by rw [this]; linarith
    exact (ENNReal.toReal_pos_iff.1 hpos).1
  obtain ⟨b, hbK, hbt⟩ := exists_interior_of_pos hK hKc hb
  have hat' : ell θ a < (t1 + t2) / 2 := by
    have : ell θ a ≤ t1 := hat
    linarith
  have hbt' : (t1 + t2) / 2 < ell θ b := by
    have : t2 < ell θ b := hbt
    linarith
  obtain ⟨z, hzK, hz⟩ := exists_interior_ell_eq hKc haK hbK hat' hbt'
  set U := interior K ∩ ({x | t1 < ell θ x} ∩ {x | ell θ x < t2}) with hU
  have hUo : IsOpen U := isOpen_interior.inter
    ((isOpen_lt continuous_const (ell_continuous θ)).inter
      (isOpen_lt (ell_continuous θ) continuous_const))
  have hUpos : 0 < volume U := hUo.measure_pos volume ⟨z, hzK, by
    show t1 < ell θ z; linarith, by show ell θ z < t2; linarith⟩
  have hUfin : volume U ≠ ⊤ :=
    ne_top_of_le_ne_top hK.measure_lt_top.ne (measure_mono fun x hx => interior_subset hx.1)
  have hA : volume (K ∩ {x | ell θ x ≤ t1}) + volume U ≤ volume (K ∩ {x | ell θ x ≤ t2}) := by
    rw [← measure_union _ hUo.measurableSet]
    · apply measure_mono
      rintro x (⟨hxK, hx⟩ | ⟨hxK, hx1, hx2⟩)
      · exact ⟨hxK, show ell θ x ≤ t2 from le_trans hx h12.le⟩
      · exact ⟨interior_subset hxK, show ell θ x ≤ t2 from le_of_lt hx2⟩
    · rw [Set.disjoint_left]
      rintro x ⟨_, hx⟩ ⟨_, hx1, _⟩
      exact absurd (show ell θ x ≤ t1 from hx) (not_le.2 hx1)
  have hA' := ENNReal.toReal_mono (vol_ne_top hK _) hA
  rw [ENNReal.toReal_add (vol_ne_top hK _) hUfin] at hA'
  have : 0 < (volume U).toReal := ENNReal.toReal_pos hUpos.ne' hUfin
  unfold V
  linarith

lemma exists_bisect {K : Set Plane} (hK : IsCompact K) (θ : ℝ) :
    ∃ t, V K θ t = (volume K).toReal / 2 := by
  obtain ⟨r0, hr⟩ := hK.isBounded.subset_closedBall (0 : Plane)
  set r := max r0 0 with hrdef
  have hr0 : 0 ≤ r := le_max_right _ _
  have hb : ∀ x ∈ K, |ell θ x| ≤ 2 * r := by
    intro x hx
    have := hr hx
    rw [mem_closedBall_zero_iff] at this
    linarith [abs_ell_le θ x, le_max_left r0 0]
  have hlo : V K θ (-(2 * r + 1)) = 0 := by
    have : K ∩ {x | ell θ x ≤ -(2 * r + 1)} = ∅ := by
      ext x
      constructor
      · rintro ⟨hx, hle⟩
        have := hb x hx
        rw [abs_le] at this
        have hle' : ell θ x ≤ -(2 * r + 1) := hle
        exfalso
        linarith
      · intro h; exact h.elim
    unfold V; rw [this, measure_empty, ENNReal.toReal_zero]
  have hhi : V K θ (2 * r + 1) = (volume K).toReal := by
    have : K ∩ {x | ell θ x ≤ 2 * r + 1} = K := by
      refine inter_eq_left.2 fun x hx => ?_
      have := hb x hx
      rw [abs_le] at this
      show ell θ x ≤ 2 * r + 1
      linarith
    unfold V; rw [this]
  have hc : Continuous (fun t => V K θ t) :=
    Continuous.comp (g := fun p : ℝ × ℝ => V K p.1 p.2) (f := fun t : ℝ => ((θ, t) : ℝ × ℝ))
      (V_continuous hK) (continuous_const.prodMk continuous_id)
  have hv0 : 0 ≤ (volume K).toReal := ENNReal.toReal_nonneg
  obtain ⟨t, -, ht⟩ := intermediate_value_Icc (show -(2 * r + 1) ≤ 2 * r + 1 by linarith)
    hc.continuousOn (show (volume K).toReal / 2 ∈ Icc (V K θ (-(2 * r + 1))) (V K θ (2 * r + 1))
      by rw [hlo, hhi]; constructor <;> linarith)
  exact ⟨t, ht⟩

lemma half_bounds {K : Set Plane} (hK : IsCompact K) (hKi : (interior K).Nonempty) :
    0 < (volume K).toReal / 2 ∧ (volume K).toReal / 2 < (volume K).toReal := by
  have : 0 < (volume K).toReal := ENNReal.toReal_pos (vol_pos_of_interior hKi).ne'
    hK.measure_lt_top.ne
  constructor <;> linarith

lemma bisect_unique {K : Set Plane} (hK : IsCompact K) (hKc : Convex ℝ K)
    (hKi : (interior K).Nonempty) {θ t1 t2 : ℝ} (h1 : V K θ t1 = (volume K).toReal / 2)
    (h2 : V K θ t2 = (volume K).toReal / 2) : t1 = t2 := by
  obtain ⟨hp, hq⟩ := half_bounds hK hKi
  by_contra hne
  rcases lt_or_gt_of_ne hne with h | h
  · have := V_strict hK hKc θ h (by rw [h1]; exact hp) (by rw [h2]; exact hq)
    linarith
  · have := V_strict hK hKc θ h (by rw [h2]; exact hp) (by rw [h1]; exact hq)
    linarith

noncomputable def tb {K : Set Plane} (hK : IsCompact K) (θ : ℝ) : ℝ :=
  Classical.choose (exists_bisect hK θ)

lemma tb_spec {K : Set Plane} (hK : IsCompact K) (θ : ℝ) :
    V K θ (tb hK θ) = (volume K).toReal / 2 :=
  Classical.choose_spec (exists_bisect hK θ)

lemma tb_continuous {K : Set Plane} (hK : IsCompact K) (hKc : Convex ℝ K)
    (hKi : (interior K).Nonempty) : Continuous (tb hK) := by
  rw [continuous_iff_continuousAt]
  intro θ0
  rw [ContinuousAt, Metric.tendsto_nhds]
  intro ε hε
  have hs0 := tb_spec hK θ0
  generalize tb hK θ0 = t0 at hs0 ⊢
  have hlo : V K θ0 (t0 - ε / 2) < (volume K).toReal / 2 := by
    rcases (V_mono hK θ0 (show t0 - ε / 2 ≤ t0 by linarith)).lt_or_eq with h | h
    · rwa [hs0] at h
    · rw [hs0] at h
      have := bisect_unique hK hKc hKi h hs0
      linarith
  have hhi : (volume K).toReal / 2 < V K θ0 (t0 + ε / 2) := by
    rcases (V_mono hK θ0 (show t0 ≤ t0 + ε / 2 by linarith)).lt_or_eq with h | h
    · rwa [hs0] at h
    · rw [hs0] at h
      have := bisect_unique hK hKc hKi h.symm hs0
      linarith
  have c1 : Continuous (fun θ => V K θ (t0 - ε / 2)) :=
    Continuous.comp (g := fun p : ℝ × ℝ => V K p.1 p.2)
      (f := fun θ : ℝ => ((θ, t0 - ε / 2) : ℝ × ℝ))
      (V_continuous hK) (continuous_id.prodMk continuous_const)
  have c2 : Continuous (fun θ => V K θ (t0 + ε / 2)) :=
    Continuous.comp (g := fun p : ℝ × ℝ => V K p.1 p.2)
      (f := fun θ : ℝ => ((θ, t0 + ε / 2) : ℝ × ℝ))
      (V_continuous hK) (continuous_id.prodMk continuous_const)
  have e1 := c1.continuousAt.eventually_lt continuousAt_const hlo
  have e2 := continuousAt_const.eventually_lt c2.continuousAt hhi
  filter_upwards [e1, e2] with θ h1 h2
  rw [Real.dist_eq, abs_sub_lt_iff]
  have hs := tb_spec hK θ
  constructor
  · by_contra h
    push Not at h
    have := V_mono hK θ (show t0 + ε / 2 ≤ tb hK θ by linarith)
    linarith
  · by_contra h
    push Not at h
    have := V_mono hK θ (show tb hK θ ≤ t0 - ε / 2 by linarith)
    linarith

lemma V_add_pi {K : Set Plane} (hK : IsCompact K) (θ t : ℝ) :
    V K (θ + Real.pi) (-t) = (volume K).toReal - V K θ t := by
  rw [← vol_ge_toReal hK]
  unfold V
  congr 3
  ext x
  simp only [mem_ofPred_eq, ell_add_pi, neg_le_neg_iff]

lemma tb_add_pi {K : Set Plane} (hK : IsCompact K) (hKc : Convex ℝ K)
    (hKi : (interior K).Nonempty) (θ : ℝ) : tb hK (θ + Real.pi) = - tb hK θ := by
  refine bisect_unique hK hKc hKi (tb_spec hK _) ?_
  rw [V_add_pi hK, tb_spec]
  ring

/-! ### Lines through interior points meet the frontier in finitely many points -/

lemma ell_inj (θ : ℝ) {x y : Plane} (h1 : ell θ x = ell θ y)
    (h2 : ell (θ + Real.pi / 2) x = ell (θ + Real.pi / 2) y) : x = y := by
  simp only [ell, Real.cos_add_pi_div_two, Real.sin_add_pi_div_two] at h1 h2
  have hc := Real.cos_sq_add_sin_sq θ
  ext i; fin_cases i
  · show x 0 = y 0
    linear_combination Real.cos θ * h1 - Real.sin θ * h2 - (x 0 - y 0) * hc
  · show x 1 = y 1
    linear_combination Real.sin θ * h1 + Real.cos θ * h2 - (x 1 - y 1) * hc

lemma no_three {K : Set Plane} (hKc : Convex ℝ K) {z x y : Plane} (hz : z ∈ interior K)
    (hx : x ∈ closure K) (hy : y ∉ interior K) (θ : ℝ) (hxz : ell θ x = ell θ z)
    (hyz : ell θ y = ell θ z)
    (hr : 0 < (ell (θ + Real.pi / 2) y - ell (θ + Real.pi / 2) z) /
      (ell (θ + Real.pi / 2) x - ell (θ + Real.pi / 2) z))
    (hr1 : (ell (θ + Real.pi / 2) y - ell (θ + Real.pi / 2) z) /
      (ell (θ + Real.pi / 2) x - ell (θ + Real.pi / 2) z) < 1)
    (hne : ell (θ + Real.pi / 2) x - ell (θ + Real.pi / 2) z ≠ 0) : False := by
  set r := (ell (θ + Real.pi / 2) y - ell (θ + Real.pi / 2) z) /
      (ell (θ + Real.pi / 2) x - ell (θ + Real.pi / 2) z) with hrdef
  have hmem : (1 - r) • z + r • x ∈ interior K :=
    hKc.openSegment_interior_closure_subset_interior hz hx
      ⟨1 - r, r, by linarith, hr, by ring, rfl⟩
  have heq : (1 - r) • z + r • x = y := by
    apply ell_inj θ
    · rw [ell_combo, hxz, hyz]; ring
    · rw [ell_combo]
      have e : (1 - r) * ell (θ + Real.pi / 2) z + r * ell (θ + Real.pi / 2) x =
          ell (θ + Real.pi / 2) z + r * (ell (θ + Real.pi / 2) x - ell (θ + Real.pi / 2) z) := by
        ring
      rw [e, hrdef, div_mul_cancel₀ _ hne]
      ring
  exact hy (heq ▸ hmem)

lemma frontier_inter_line_finite {K : Set Plane} (hKc : Convex ℝ K) {z : Plane}
    (hz : z ∈ interior K) (θ : ℝ) :
    (frontier K ∩ {x | ell θ x = ell θ z}).Finite := by
  set m := ell (θ + Real.pi / 2) with hm
  have key : ∀ x ∈ frontier K ∩ {x | ell θ x = ell θ z},
      ∀ y ∈ frontier K ∩ {x | ell θ x = ell θ z},
      (m z < m y ∧ m y < m x) ∨ (m x < m y ∧ m y < m z) → False := by
    rintro x ⟨hxf, hxl⟩ y ⟨hyf, hyl⟩ h
    have hne : m x - m z ≠ 0 := by
      rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> intro h0 <;> linarith
    refine no_three hKc hz hxf.1 hyf.2 θ hxl hyl ?_ ?_ hne
    · rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact div_pos (by linarith) (by linarith)
      · exact div_pos_of_neg_of_neg (by linarith) (by linarith)
    · rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [div_lt_one (by linarith)]; linarith
      · rw [div_lt_one_of_neg (by linarith)]; linarith
  have hsplit : frontier K ∩ {x | ell θ x = ell θ z} ⊆
      {x | x ∈ frontier K ∩ {x | ell θ x = ell θ z} ∧ m z < m x} ∪
      {x | x ∈ frontier K ∩ {x | ell θ x = ell θ z} ∧ m x < m z} := by
    intro x hx
    rcases lt_trichotomy (m x) (m z) with h | h | h
    · exact Or.inr ⟨hx, h⟩
    · exfalso
      have : x = z := ell_inj θ hx.2 h
      exact hx.1.2 (this ▸ hz)
    · exact Or.inl ⟨hx, h⟩
  refine Set.Finite.subset (Set.Finite.union ?_ ?_) hsplit
  · refine Set.Subsingleton.finite fun x hx y hy => ?_
    by_contra hxy
    have hm' : m x ≠ m y := fun h => hxy (ell_inj θ (hx.1.2.trans hy.1.2.symm) h)
    rcases lt_or_gt_of_ne hm' with h | h
    · exact key y hy.1 x hx.1 (Or.inl ⟨hx.2, h⟩)
    · exact key x hx.1 y hy.1 (Or.inl ⟨hy.2, h⟩)
  · refine Set.Subsingleton.finite fun x hx y hy => ?_
    by_contra hxy
    have hm' : m x ≠ m y := fun h => hxy (ell_inj θ (hx.1.2.trans hy.1.2.symm) h)
    rcases lt_or_gt_of_ne hm' with h | h
    · exact key x hx.1 y hy.1 (Or.inr ⟨h, hy.2⟩)
    · exact key y hy.1 x hx.1 (Or.inr ⟨h, hx.2⟩)

/-! ### Frontier of a cut piece -/

lemma frontier_cut_le {K : Set Plane} (hK : IsCompact K) (θ t : ℝ) :
    frontier (K ∩ {x | ell θ x ≤ t}) =
      (frontier K ∩ {x | ell θ x < t}) ∪ (K ∩ {x | ell θ x = t}) := by
  have hc : IsClosed (K ∩ {x | ell θ x ≤ t}) := hK.isClosed.inter (isClosed_le' θ t)
  ext x
  rw [frontier, hc.closure_eq, interior_inter, interior_le_eq, frontier, hK.isClosed.closure_eq]
  constructor
  · rintro ⟨⟨hxK, hxt⟩, hn⟩
    rcases (show ell θ x ≤ t from hxt).lt_or_eq with h | h
    · exact Or.inl ⟨⟨hxK, fun hi => hn ⟨hi, h⟩⟩, h⟩
    · exact Or.inr ⟨hxK, h⟩
  · rintro (⟨⟨hxK, hxi⟩, h⟩ | ⟨hxK, h⟩)
    · exact ⟨⟨hxK, show ell θ x ≤ t from le_of_lt h⟩, fun hi => hxi hi.1⟩
    · refine ⟨⟨hxK, show ell θ x ≤ t from le_of_eq h⟩, fun hi => ?_⟩
      have : ell θ x < t := hi.2
      rw [show ell θ x = t from h] at this
      exact lt_irrefl t this

lemma frontier_cut_ge {K : Set Plane} (hK : IsCompact K) (θ t : ℝ) :
    frontier (K ∩ {x | t ≤ ell θ x}) =
      (frontier K ∩ {x | t < ell θ x}) ∪ (K ∩ {x | ell θ x = t}) := by
  have hc : IsClosed (K ∩ {x | t ≤ ell θ x}) := hK.isClosed.inter (isClosed_ge' θ t)
  ext x
  rw [frontier, hc.closure_eq, interior_inter, interior_ge_eq, frontier, hK.isClosed.closure_eq]
  constructor
  · rintro ⟨⟨hxK, hxt⟩, hn⟩
    rcases (show t ≤ ell θ x from hxt).lt_or_eq with h | h
    · exact Or.inl ⟨⟨hxK, fun hi => hn ⟨hi, h⟩⟩, h⟩
    · exact Or.inr ⟨hxK, h.symm⟩
  · rintro (⟨⟨hxK, hxi⟩, h⟩ | ⟨hxK, h⟩)
    · exact ⟨⟨hxK, show t ≤ ell θ x from le_of_lt h⟩, fun hi => hxi hi.1⟩
    · refine ⟨⟨hxK, show t ≤ ell θ x from le_of_eq (show ell θ x = t from h).symm⟩,
        fun hi => ?_⟩
      have : t < ell θ x := hi.2
      rw [show ell θ x = t from h] at this
      exact lt_irrefl t this

lemma perimeter_cut_le {K : Set Plane} (hK : IsCompact K) (θ t : ℝ) :
    perimeter (K ∩ {x | ell θ x ≤ t}) =
      (μH[1]).restrict (frontier K) {x | ell θ x < t} + μH[1] (K ∩ {x | ell θ x = t}) := by
  unfold perimeter
  rw [frontier_cut_le hK, measure_union, Measure.restrict_apply, inter_comm]
  · exact measurableSet_lt (ell_continuous θ).measurable measurable_const
  · rw [Set.disjoint_left]
    rintro x ⟨_, h1⟩ ⟨_, h2⟩
    have : ell θ x < t := h1
    rw [show ell θ x = t from h2] at this
    exact lt_irrefl t this
  · exact hK.isClosed.measurableSet.inter
      (measurableSet_eq_fun (ell_continuous θ).measurable measurable_const)

lemma perimeter_cut_ge {K : Set Plane} (hK : IsCompact K) (θ t : ℝ) :
    perimeter (K ∩ {x | t ≤ ell θ x}) =
      (μH[1]).restrict (frontier K) {x | t < ell θ x} + μH[1] (K ∩ {x | ell θ x = t}) := by
  unfold perimeter
  rw [frontier_cut_ge hK, measure_union, Measure.restrict_apply, inter_comm]
  · exact measurableSet_lt measurable_const (ell_continuous θ).measurable
  · rw [Set.disjoint_left]
    rintro x ⟨_, h1⟩ ⟨_, h2⟩
    have : t < ell θ x := h1
    rw [show ell θ x = t from h2] at this
    exact lt_irrefl t this
  · exact hK.isClosed.measurableSet.inter
      (measurableSet_eq_fun (ell_continuous θ).measurable measurable_const)

/-! ### The `n = 2` theorem -/

lemma exists_interior_on_bisector {K : Set Plane} (hK : IsCompact K) (hKc : Convex ℝ K)
    (hKi : (interior K).Nonempty) (θ : ℝ) : ∃ z ∈ interior K, ell θ z = tb hK θ := by
  obtain ⟨hp, hq⟩ := half_bounds hK hKi
  have hs := tb_spec hK θ
  have ha : 0 < volume (K ∩ {x | ell θ x ≤ tb hK θ}) := by
    refine (ENNReal.toReal_pos_iff.1 ?_).1
    change 0 < V K θ (tb hK θ); rw [hs]; exact hp
  have hb : 0 < volume (K ∩ {x | tb hK θ ≤ ell θ x}) := by
    refine (ENNReal.toReal_pos_iff.1 ?_).1
    rw [vol_ge_toReal hK, hs]; linarith
  obtain ⟨a, haK, hat⟩ := exists_interior_of_pos hK hKc ha
  obtain ⟨b, hbK, hbt⟩ := exists_interior_of_pos hK hKc hb
  have hat : ell θ a ≤ tb hK θ := hat
  have hbt : tb hK θ ≤ ell θ b := hbt
  rcases hat.lt_or_eq with h1 | h1
  · rcases hbt.lt_or_eq with h2 | h2
    · exact exists_interior_ell_eq hKc haK hbK h1 h2
    · exact ⟨b, hbK, h2.symm⟩
  · exact ⟨a, haK, h1⟩

noncomputable def Gf {K : Set Plane} (hK : IsCompact K) (θ : ℝ) : ℝ :=
  ((μH[1] : Measure Plane).restrict (frontier K) {x | ell θ x < tb hK θ}).toReal

lemma hfin {K : Set Plane} (hKp : perimeter K ≠ ⊤) (S : Set Plane) :
    (μH[1] : Measure Plane).restrict (frontier K) S ≠ ⊤ := by
  refine ne_top_of_le_ne_top ?_ (measure_mono (subset_univ S))
  rw [Measure.restrict_apply MeasurableSet.univ, univ_inter]
  exact hKp

lemma Gf_continuous {K : Set Plane} (hK : IsCompact K) (hKc : Convex ℝ K)
    (hKi : (interior K).Nonempty) (hKp : perimeter K ≠ ⊤) : Continuous (Gf hK) := by
  have : NullSingletonClass (μH[1] : Measure Plane) :=
    Measure.nullSingletonClass_hausdorff Plane one_pos
  rw [continuous_iff_continuousAt]
  intro θ0
  obtain ⟨z, hz, hzt⟩ := exists_interior_on_bisector hK hKc hKi θ0
  have hline : (μH[1] : Measure Plane).restrict (frontier K) {x | ell θ0 x = tb hK θ0} = 0 := by
    rw [Measure.restrict_apply
      (measurableSet_eq_fun (ell_continuous θ0).measurable measurable_const), inter_comm,
      ← hzt]
    exact (frontier_inter_line_finite hKc hz θ0).measure_zero _
  have h := (tendsto_slab ((μH[1] : Measure Plane).restrict (frontier K)) univ
    MeasurableSet.univ (hfin hKp _) θ0 (tb hK θ0) hline).2
  simp only [univ_inter] at h
  have hp : Tendsto (fun θ => (θ, tb hK θ)) (𝓝 θ0) (𝓝 (θ0, tb hK θ0)) :=
    (continuous_id.prodMk (tb_continuous hK hKc hKi)).continuousAt
  have h2 := (ENNReal.tendsto_toReal (hfin hKp {x | ell θ0 x < tb hK θ0})).comp (h.comp hp)
  exact h2

lemma Gf_add_pi {K : Set Plane} (hK : IsCompact K) (hKc : Convex ℝ K)
    (hKi : (interior K).Nonempty) (θ : ℝ) :
    Gf hK (θ + Real.pi) =
      ((μH[1] : Measure Plane).restrict (frontier K) {x | tb hK θ < ell θ x}).toReal := by
  unfold Gf
  rw [tb_add_pi hK hKc hKi]
  congr 2
  ext x
  simp only [mem_ofPred_eq, ell_add_pi, neg_lt_neg_iff]

lemma Gf_add_two_pi {K : Set Plane} (hK : IsCompact K) (hKc : Convex ℝ K)
    (hKi : (interior K).Nonempty) (θ : ℝ) : Gf hK (θ + Real.pi + Real.pi) = Gf hK θ := by
  unfold Gf
  rw [tb_add_pi hK hKc hKi, tb_add_pi hK hKc hKi, neg_neg]
  congr 2
  ext x
  simp only [mem_ofPred_eq, ell_add_pi, neg_neg]

lemma exists_fair_line {K : Set Plane} (hK : IsCompact K) (hKc : Convex ℝ K)
    (hKi : (interior K).Nonempty) (hKp : perimeter K ≠ ⊤) :
    ∃ θ, (μH[1] : Measure Plane).restrict (frontier K) {x | ell θ x < tb hK θ} =
      (μH[1] : Measure Plane).restrict (frontier K) {x | tb hK θ < ell θ x} := by
  have hGc := Gf_continuous hK hKc hKi hKp
  have hfc : Continuous (fun θ => Gf hK θ - Gf hK (θ + Real.pi)) :=
    hGc.sub (hGc.comp (continuous_id.add continuous_const))
  have hfpi : Gf hK Real.pi - Gf hK (Real.pi + Real.pi) = -(Gf hK 0 - Gf hK (0 + Real.pi)) := by
    have := Gf_add_two_pi hK hKc hKi 0
    rw [zero_add] at this
    rw [this, zero_add]
    ring
  obtain ⟨θ, hθ⟩ : ∃ θ, Gf hK θ - Gf hK (θ + Real.pi) = 0 := by
    rcases le_total (Gf hK 0 - Gf hK (0 + Real.pi)) 0 with h | h
    · obtain ⟨θ, -, hθ⟩ := intermediate_value_Icc Real.pi_pos.le hfc.continuousOn
        (show (0 : ℝ) ∈ Icc (Gf hK 0 - Gf hK (0 + Real.pi))
          (Gf hK Real.pi - Gf hK (Real.pi + Real.pi)) by
          rw [hfpi]; constructor <;> linarith)
      exact ⟨θ, hθ⟩
    · obtain ⟨θ, -, hθ⟩ := intermediate_value_Icc' Real.pi_pos.le hfc.continuousOn
        (show (0 : ℝ) ∈ Icc (Gf hK Real.pi - Gf hK (Real.pi + Real.pi))
          (Gf hK 0 - Gf hK (0 + Real.pi)) by
          rw [hfpi]; constructor <;> linarith)
      exact ⟨θ, hθ⟩
  refine ⟨θ, ?_⟩
  have h1 : Gf hK θ = Gf hK (θ + Real.pi) := by linarith
  rw [Gf_add_pi hK hKc hKi] at h1
  exact (ENNReal.toReal_eq_toReal_iff' (hfin hKp _) (hfin hKp _)).1 h1

/-- A fair partition into `p` pieces of a set `K`. -/
def IsFair (K : Set Plane) (p : ℕ) (Q : Fin p → Set Plane) : Prop :=
  (∀ i, IsCompact (Q i) ∧ Convex ℝ (Q i)) ∧
  (∀ i j, i ≠ j → Disjoint (interior (Q i)) (interior (Q j))) ∧
  (⋃ i, Q i) = K ∧
  (∀ i j, volume (Q i) = volume (Q j)) ∧
  (∀ i j, perimeter (Q i) = perimeter (Q j))

theorem fair_two (K : Set Plane) (hK : IsCompact K) (hKc : Convex ℝ K)
    (hKi : (interior K).Nonempty) (hKp : perimeter K ≠ ⊤) :
    ∃ Q : Fin 2 → Set Plane, IsFair K 2 Q := by
  obtain ⟨θ, hper⟩ := exists_fair_line hK hKc hKi hKp
  have hvol : volume (K ∩ {x | ell θ x ≤ tb hK θ}) = volume (K ∩ {x | tb hK θ ≤ ell θ x}) := by
    refine (ENNReal.toReal_eq_toReal_iff' (vol_ne_top hK _) (vol_ne_top hK _)).1 ?_
    rw [vol_ge_toReal hK]
    change V K θ (tb hK θ) = _ - V K θ (tb hK θ)
    rw [tb_spec]; ring
  have hp : perimeter (K ∩ {x | ell θ x ≤ tb hK θ}) =
      perimeter (K ∩ {x | tb hK θ ≤ ell θ x}) := by
    rw [perimeter_cut_le hK, perimeter_cut_ge hK, hper]
  have hd : Disjoint (interior (K ∩ {x | ell θ x ≤ tb hK θ}))
      (interior (K ∩ {x | tb hK θ ≤ ell θ x})) := by
    rw [interior_inter, interior_inter, interior_le_eq, interior_ge_eq, Set.disjoint_left]
    rintro x ⟨_, h1⟩ ⟨_, h2⟩
    exact lt_asymm (show ell θ x < tb hK θ from h1) (show tb hK θ < ell θ x from h2)
  generalize tb hK θ = t at hvol hp hd
  refine ⟨![K ∩ {x | ell θ x ≤ t}, K ∩ {x | t ≤ ell θ x}], ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i
    · exact ⟨hK.inter_right (isClosed_le' θ t), hKc.inter (convex_le θ t)⟩
    · exact ⟨hK.inter_right (isClosed_ge' θ t), hKc.inter (convex_ge θ t)⟩
  · intro i j hij
    fin_cases i <;> fin_cases j
    · exact absurd rfl hij
    · exact hd
    · exact hd.symm
    · exact absurd rfl hij
  · ext x
    simp only [mem_iUnion, Fin.exists_fin_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      mem_inter_iff, mem_ofPred_eq]
    constructor
    · rintro (⟨h, -⟩ | ⟨h, -⟩) <;> exact h
    · intro h
      rcases le_total (ell θ x) t with h' | h'
      · exact Or.inl ⟨h, h'⟩
      · exact Or.inr ⟨h, h'⟩
  · intro i j
    fin_cases i <;> fin_cases j <;> simp [hvol]
  · intro i j
    fin_cases i <;> fin_cases j <;> simp [hp]

end Two

lemma ext2 {x y : Plane} (h0 : x 0 = y 0) (h1 : x 1 = y 1) : x = y := by
  ext i
  fin_cases i
  · exact h0
  · exact h1

lemma inner_eq (x y : Plane) : inner ℝ x y = x 0 * y 0 + x 1 * y 1 := by
  simp [PiLp.inner_apply, Fin.sum_univ_two]
  ring

lemma norm_sq_eq (x : Plane) : ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_eq]; ring

/-- Orthogonal unit vector rotated `-π/2` from `u`. -/
def perp (u : Plane) : Plane := WithLp.toLp 2 ![u 1, -u 0]

@[simp] lemma perp_0 (u : Plane) : perp u 0 = u 1 := rfl
@[simp] lemma perp_1 (u : Plane) : perp u 1 = -u 0 := rfl

lemma norm_perp {u : Plane} (hu : ‖u‖ = 1) : ‖perp u‖ = 1 := by
  have hsq : ‖perp u‖ ^ 2 = 1 := by
    rw [norm_sq_eq]
    have h0 : ‖u‖ ^ 2 = 1 := by rw [hu, one_pow]
    rw [norm_sq_eq] at h0
    simp only [perp_0, perp_1]
    linarith
  nlinarith [norm_nonneg (perp u)]

lemma inner_perp_self (u : Plane) : inner ℝ (perp u) u = 0 := by
  rw [inner_eq, perp_0, perp_1]
  ring

lemma inner_self_perp (u : Plane) : inner ℝ u (perp u) = 0 := by
  rw [real_inner_comm, inner_perp_self]

lemma inner_self_eq_one {u : Plane} (hu : ‖u‖ = 1) : inner ℝ u u = 1 := by
  rw [real_inner_self_eq_norm_sq, hu, one_pow]

lemma inner_perp_perp {u : Plane} (hu : ‖u‖ = 1) : inner ℝ (perp u) (perp u) = 1 := by
  rw [real_inner_self_eq_norm_sq, norm_perp hu, one_pow]

lemma basis_expand {u : Plane} (hu : ‖u‖ = 1) (y : Plane) :
    y = inner ℝ y (perp u) • perp u + inner ℝ y u • u := by
  have hsq : u 0 ^ 2 + u 1 ^ 2 = 1 := by
    rw [← norm_sq_eq, hu, one_pow]
  apply ext2 <;> simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, inner_eq, perp_0, perp_1]
  · calc y 0 = y 0 * (u 0 ^ 2 + u 1 ^ 2) := by rw [hsq, mul_one]
      _ = (y 0 * u 1 + y 1 * -u 0) * u 1 + (y 0 * u 0 + y 1 * u 1) * u 0 := by ring
  · calc y 1 = y 1 * (u 0 ^ 2 + u 1 ^ 2) := by rw [hsq, mul_one]
      _ = (y 0 * u 1 + y 1 * -u 0) * -u 0 + (y 0 * u 0 + y 1 * u 1) * u 1 := by ring

lemma norm_sq_basis {u : Plane} (hu : ‖u‖ = 1) (y : Plane) :
    ‖y‖ ^ 2 = inner ℝ y (perp u) ^ 2 + inner ℝ y u ^ 2 := by
  have hsq : u 0 ^ 2 + u 1 ^ 2 = 1 := by
    rw [← norm_sq_eq, hu, one_pow]
  rw [norm_sq_eq, inner_eq, inner_eq, perp_0, perp_1]
  calc y 0 ^ 2 + y 1 ^ 2 = (y 0 ^ 2 + y 1 ^ 2) * (u 0 ^ 2 + u 1 ^ 2) := by rw [hsq, mul_one]
    _ = (y 0 * u 1 + y 1 * -u 0) ^ 2 + (y 0 * u 0 + y 1 * u 1) ^ 2 := by ring

lemma norm_polar {u : Plane} (hu : ‖u‖ = 1) (r θ : ℝ) :
    ‖r • (Real.cos θ • perp u + Real.sin θ • u)‖ ^ 2 = r ^ 2 := by
  rw [norm_sq_basis hu, real_inner_smul_left, real_inner_smul_left,
    inner_add_left, inner_add_left, real_inner_smul_left, real_inner_smul_left,
    real_inner_smul_left, real_inner_smul_left,
    inner_perp_perp hu, inner_self_perp u, inner_perp_self u, inner_self_eq_one hu]
  linear_combination r ^ 2 * Real.cos_sq_add_sin_sq θ

/-- Linear rotation by angle `θ` about the origin. -/
noncomputable def rotLin (θ : ℝ) : Plane ≃ₗᵢ[ℝ] Plane where
  toFun x := WithLp.toLp 2 ![Real.cos θ * x 0 - Real.sin θ * x 1,
    Real.sin θ * x 0 + Real.cos θ * x 1]
  invFun x := WithLp.toLp 2 ![Real.cos (-θ) * x 0 - Real.sin (-θ) * x 1,
    Real.sin (-θ) * x 0 + Real.cos (-θ) * x 1]
  map_add' x y := by
    apply ext2 <;> simp <;> ring
  map_smul' r x := by
    apply ext2 <;> simp <;> ring
  left_inv x := by
    have hc := Real.cos_sq_add_sin_sq θ
    apply ext2 <;> simp [Real.cos_neg, Real.sin_neg]
    · linear_combination x 0 * hc
    · linear_combination x 1 * hc
  right_inv x := by
    have hc := Real.cos_sq_add_sin_sq θ
    apply ext2 <;> simp [Real.cos_neg, Real.sin_neg]
    · linear_combination x 0 * hc
    · linear_combination x 1 * hc
  norm_map' x := by
    have hsq : ‖WithLp.toLp 2 ![Real.cos θ * x 0 - Real.sin θ * x 1,
        Real.sin θ * x 0 + Real.cos θ * x 1]‖ ^ 2 = ‖x‖ ^ 2 := by
      rw [norm_sq_eq, norm_sq_eq]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
      linear_combination (x 0 ^ 2 + x 1 ^ 2) * Real.cos_sq_add_sin_sq θ
    exact sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _) |>.1 hsq

@[simp] lemma rotLin_0 (θ : ℝ) (x : Plane) :
    rotLin θ x 0 = Real.cos θ * x 0 - Real.sin θ * x 1 := rfl

@[simp] lemma rotLin_1 (θ : ℝ) (x : Plane) :
    rotLin θ x 1 = Real.sin θ * x 0 + Real.cos θ * x 1 := rfl

lemma rotLin_add (θ₁ θ₂ : ℝ) (x : Plane) :
    rotLin θ₁ (rotLin θ₂ x) = rotLin (θ₁ + θ₂) x := by
  apply ext2 <;> simp [Real.cos_add, Real.sin_add] <;> ring

lemma rotLin_zero (x : Plane) : rotLin 0 x = x := by
  apply ext2 <;> simp

lemma rotLin_two_pi (x : Plane) : rotLin (2 * Real.pi) x = x := by
  apply ext2 <;> simp

lemma rotLin_pi (x : Plane) : rotLin Real.pi x = -x := by
  apply ext2 <;> simp

lemma rotLin_perp (θ : ℝ) (u : Plane) :
    rotLin θ (perp u) = Real.cos θ • perp u + Real.sin θ • u := by
  apply ext2
  · simp
  · simp; ring

lemma rotLin_unit (θ : ℝ) (u : Plane) :
    rotLin θ u = -Real.sin θ • perp u + Real.cos θ • u := by
  apply ext2
  · simp; ring
  · simp

lemma inner_neg_rotLin_unit (α : ℝ) (u y : Plane) :
    inner ℝ y (-rotLin α u) =
      Real.sin α * inner ℝ y (perp u) - Real.cos α * inner ℝ y u := by
  rw [rotLin_unit, neg_add, neg_smul, neg_neg, ← neg_smul,
    inner_add_right, real_inner_smul_right, real_inner_smul_right]
  ring

/-- Affine rotation about `c` by angle `θ`. -/
noncomputable def rotEquiv (c : Plane) (θ : ℝ) : Plane ≃ᵃⁱ[ℝ] Plane :=
  (AffineIsometryEquiv.constVAdd ℝ Plane (-c)).trans
    ((rotLin θ).toAffineIsometryEquiv.trans (AffineIsometryEquiv.constVAdd ℝ Plane c))

lemma rotEquiv_apply (c : Plane) (θ : ℝ) (x : Plane) : rotEquiv c θ x = rot c θ x := by
  simp only [rotEquiv, rot, AffineIsometryEquiv.coe_trans, Function.comp_apply,
    AffineIsometryEquiv.coe_constVAdd, vadd_eq_add, LinearIsometryEquiv.coe_toAffineIsometryEquiv]
  apply ext2
  · simp [rotLin_0, sub_eq_add_neg]; ring
  · simp [rotLin_1, sub_eq_add_neg]; ring

lemma rotEquiv_sub (c : Plane) (θ : ℝ) (x : Plane) : rotEquiv c θ x - c = rotLin θ (x - c) := by
  rw [rotEquiv_apply, rot, add_sub_cancel_left]
  rfl

lemma rotEquiv_add (c : Plane) (θ₁ θ₂ : ℝ) (x : Plane) :
    rotEquiv c θ₁ (rotEquiv c θ₂ x) = rotEquiv c (θ₁ + θ₂) x := by
  have : rotEquiv c θ₁ (rotEquiv c θ₂ x) - c = rotEquiv c (θ₁ + θ₂) x - c := by
    rw [rotEquiv_sub, rotEquiv_sub, rotEquiv_sub, rotLin_add]
  exact sub_left_injective this

lemma rotEquiv_zero (c x : Plane) : rotEquiv c 0 x = x := by
  have : rotEquiv c 0 x - c = x - c := by rw [rotEquiv_sub, rotLin_zero]
  exact sub_left_injective this

lemma rotEquiv_two_pi (c x : Plane) : rotEquiv c (2 * Real.pi) x = x := by
  have : rotEquiv c (2 * Real.pi) x - c = x - c := by rw [rotEquiv_sub, rotLin_two_pi]
  exact sub_left_injective this

lemma rotEquiv_iter (c : Plane) (θ : ℝ) (k : ℕ) (x : Plane) :
    (rotEquiv c θ)^[k] x = rotEquiv c (k * θ) x := by
  induction k with
  | zero => simp [rotEquiv_zero]
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih, rotEquiv_add]
    congr 1; push_cast; ring

/-- Linear reflection across the line orthogonal to `u` (`‖u‖ = 1`). -/
noncomputable def reflLin (u : Plane) (hu : ‖u‖ = 1) : Plane ≃ₗᵢ[ℝ] Plane where
  toFun x := x - (2 * inner ℝ x u) • u
  invFun x := x - (2 * inner ℝ x u) • u
  map_add' x y := by rw [inner_add_left, mul_add, add_smul]; abel
  map_smul' r x := by rw [real_inner_smul_left, RingHom.id_apply]; module
  left_inv x := by
    change (x - (2 * inner ℝ x u) • u) - (2 * inner ℝ (x - (2 * inner ℝ x u) • u) u) • u = x
    rw [inner_sub_left, real_inner_smul_left, inner_self_eq_one hu]
    module
  right_inv x := by
    change (x - (2 * inner ℝ x u) • u) - (2 * inner ℝ (x - (2 * inner ℝ x u) • u) u) • u = x
    rw [inner_sub_left, real_inner_smul_left, inner_self_eq_one hu]
    module
  norm_map' x := by
    have hsq : ‖x - (2 * inner ℝ x u) • u‖ ^ 2 = ‖x‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq,
        inner_sub_left, inner_sub_right, inner_sub_right,
        real_inner_smul_left, real_inner_smul_right, real_inner_smul_right,
        real_inner_smul_left, real_inner_comm u x, inner_self_eq_one hu]
      ring
    exact sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _) |>.1 hsq

/-- Affine reflection across the line through `c` orthogonal to `u` (`‖u‖ = 1`). -/
noncomputable def reflEquiv (c u : Plane) (hu : ‖u‖ = 1) : Plane ≃ᵃⁱ[ℝ] Plane :=
  (AffineIsometryEquiv.constVAdd ℝ Plane (-c)).trans
    ((reflLin u hu).toAffineIsometryEquiv.trans (AffineIsometryEquiv.constVAdd ℝ Plane c))

lemma reflEquiv_apply (c u : Plane) (hu : ‖u‖ = 1) (x : Plane) :
    reflEquiv c u hu x = x - (2 * inner ℝ (x - c) u) • u := by
  simp only [reflEquiv, AffineIsometryEquiv.coe_trans, Function.comp_apply,
    AffineIsometryEquiv.coe_constVAdd, vadd_eq_add, LinearIsometryEquiv.coe_toAffineIsometryEquiv]
  change c + ((reflLin u hu) (-c + x)) = x - (2 * inner ℝ (x - c) u) • u
  change c + ((-c + x) - (2 * inner ℝ (-c + x) u) • u) = x - (2 * inner ℝ (x - c) u) • u
  rw [neg_add_eq_sub]
  abel

lemma reflEquiv_sub (c u : Plane) (hu : ‖u‖ = 1) (x : Plane) :
    reflEquiv c u hu x - c = reflLin u hu (x - c) := by
  rw [reflEquiv_apply]
  change x - (2 * inner ℝ (x - c) u) • u - c = (x - c) - (2 * inner ℝ (x - c) u) • u
  abel

lemma reflEquiv_invol (c u : Plane) (hu : ‖u‖ = 1) (x : Plane) :
    reflEquiv c u hu (reflEquiv c u hu x) = x := by
  have : reflEquiv c u hu (reflEquiv c u hu x) - c = x - c := by
    rw [reflEquiv_sub, reflEquiv_sub]
    exact (reflLin u hu).left_inv (x - c)
  exact sub_left_injective this

lemma reflLin_perp (u : Plane) (hu : ‖u‖ = 1) : reflLin u hu (perp u) = perp u := by
  change perp u - (2 * inner ℝ (perp u) u) • u = perp u
  rw [inner_perp_self, mul_zero, zero_smul, sub_zero]

lemma reflLin_unit (u : Plane) (hu : ‖u‖ = 1) : reflLin u hu u = -u := by
  change u - (2 * inner ℝ u u) • u = -u
  rw [inner_self_eq_one hu]; module

lemma rotEquiv_center (c : Plane) (θ : ℝ) : rotEquiv c θ c = c := by
  simp [rotEquiv_apply, rot]

lemma rotEquiv_image_eq {K : Set Plane} {c : Plane} {θ : ℝ}
    (hrot : rot c θ '' K = K) : (rotEquiv c θ) '' K = K := by
  ext x
  calc x ∈ (rotEquiv c θ) '' K ↔ x ∈ rot c θ '' K := by simp [rotEquiv_apply]
    _ ↔ x ∈ K := by rw [hrot]

lemma rotLin_fix_eq_zero {θ : ℝ} (hcos : Real.cos θ ≠ 1) {S : Plane}
    (hS : rotLin θ S = S) : S = 0 := by
  have e0 : Real.cos θ * S 0 - Real.sin θ * S 1 = S 0 := by
    rw [← rotLin_0 θ S, hS]
  have e1 : Real.sin θ * S 0 + Real.cos θ * S 1 = S 1 := by
    rw [← rotLin_1 θ S, hS]
  have hsq : (1 - Real.cos θ) * (S 0 ^ 2 + S 1 ^ 2) = 0 := by
    linear_combination (-S 0) * e0 + (-S 1) * e1
  have h1c : 1 - Real.cos θ ≠ 0 := sub_ne_zero.2 hcos.symm
  have hs0 : S 0 ^ 2 + S 1 ^ 2 = 0 := (mul_eq_zero.1 hsq).resolve_left h1c
  have h0 : S 0 = 0 := by nlinarith [sq_nonneg (S 0), sq_nonneg (S 1)]
  have h1 : S 1 = 0 := by nlinarith [sq_nonneg (S 0), sq_nonneg (S 1)]
  exact ext2 h0 h1

lemma rot_center_mem_interior {K : Set Plane} (hKc : Convex ℝ K)
    (hKi : (interior K).Nonempty) {m : ℕ} (hm : 2 ≤ m) (c : Plane)
    (hrot : rot c (2 * Real.pi / m) '' K = K) : c ∈ interior K := by
  obtain ⟨x0, hx0⟩ := hKi
  set θ := 2 * Real.pi / m with hθ
  have hRint : ∀ k : ℕ, (rotEquiv c θ)^[k] x0 ∈ interior K := by
    intro k
    induction k with
    | zero => simpa using hx0
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      have himg : (rotEquiv c θ) '' interior K = interior K := by
        have h1 := (rotEquiv c θ).toHomeomorph.image_interior K
        rw [AffineIsometryEquiv.coe_toHomeomorph] at h1
        rw [h1, rotEquiv_image_eq hrot]
      rw [← himg]
      exact ⟨_, ih, rfl⟩
  set S : Plane := ∑ k ∈ Finset.range m, rotLin (k * θ) (x0 - c) with hSdef
  have hRS : rotLin θ S = S := by
    rw [hSdef, map_sum]
    have hstep : ∀ k ∈ Finset.range m,
        rotLin θ (rotLin (k * θ) (x0 - c)) = rotLin (((k + 1 : ℕ) : ℝ) * θ) (x0 - c) := by
      intro k _
      rw [rotLin_add]
      congr 1; push_cast; ring
    rw [Finset.sum_congr rfl hstep]
    have hm' : m ≠ 0 := by omega
    have hmn : m = (m - 1) + 1 := (Nat.sub_add_cancel (by omega)).symm
    have h2pi : (((m - 1 + 1 : ℕ) : ℝ) * θ) = 2 * Real.pi := by
      rw [← hmn, hθ]
      have hm0 : (m : ℝ) ≠ 0 := by exact_mod_cast hm'
      field_simp
    conv_lhs => rw [hmn, Finset.sum_range_succ, h2pi, rotLin_two_pi]
    conv_rhs => rw [hmn, Finset.sum_range_succ']
    simp only [Nat.cast_zero, zero_mul, rotLin_zero]
  have hcos : Real.cos θ ≠ 1 := by
    by_cases hm2 : m = 2
    · subst hm2
      rw [hθ]
      have : (2 * Real.pi / ((2 : ℕ) : ℝ)) = Real.pi := by norm_num
      rw [this, Real.cos_pi]
      norm_num
    · have hm3 : 3 ≤ m := by omega
      have hpos : 0 < θ := by rw [hθ]; positivity
      have hlt : θ < Real.pi := by
        rw [hθ, div_lt_iff₀ (by positivity)]
        have : (3 : ℝ) ≤ m := by exact_mod_cast hm3
        nlinarith [Real.pi_pos]
      have hsin : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hpos hlt
      intro hc
      have h1 := Real.cos_sq_add_sin_sq θ
      rw [hc] at h1
      nlinarith
  have hS0 : S = 0 := rotLin_fix_eq_zero hcos hRS
  have hmem : ∑ k ∈ Finset.range m, (1 / (m : ℝ)) • (rotEquiv c θ)^[k] x0 ∈ interior K := by
    refine hKc.interior.sum_mem (fun _ _ => by positivity) ?_ (fun k _ => hRint k)
    simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    have hm0 : (m : ℝ) ≠ 0 := by exact_mod_cast (by omega : m ≠ 0)
    field_simp
  have heq : ∑ k ∈ Finset.range m, (1 / (m : ℝ)) • (rotEquiv c θ)^[k] x0 = c := by
    have hterm : ∀ k ∈ Finset.range m,
        (1 / (m : ℝ)) • (rotEquiv c θ)^[k] x0 =
          (1 / (m : ℝ)) • c + (1 / (m : ℝ)) • rotLin (k * θ) (x0 - c) := by
      intro k _
      rw [rotEquiv_iter, rotEquiv_apply, rot, ← smul_add]
      congr 2
    rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, ← Finset.smul_sum,
      ← Finset.smul_sum, ← hSdef, hS0, smul_zero, add_zero]
    rw [Finset.sum_const, Finset.card_range, ← Nat.cast_smul_eq_nsmul ℝ m c, smul_smul]
    have hm0 : (m : ℝ) ≠ 0 := by exact_mod_cast (by omega : m ≠ 0)
    rw [one_div_mul_cancel hm0, one_smul]
  rwa [heq] at hmem

/-- Polar angle in `[0, 2π)` of `y` with respect to positively oriented orthonormal frame `(perp u, u)`. -/
noncomputable def ang (u y : Plane) : ℝ :=
  toIcoMod Real.two_pi_pos 0 (⟨inner ℝ y (perp u), inner ℝ y u⟩ : ℂ).arg

lemma ang_mem_Ico (u y : Plane) : ang u y ∈ Set.Ico 0 (2 * Real.pi) := by
  have h := toIcoMod_mem_Ico Real.two_pi_pos 0 (⟨inner ℝ y (perp u), inner ℝ y u⟩ : ℂ).arg
  rw [zero_add] at h
  exact h

lemma inner_ang {u : Plane} (hu : ‖u‖ = 1) (y : Plane) :
    inner ℝ y (perp u) = ‖y‖ * Real.cos (ang u y) ∧
    inner ℝ y u = ‖y‖ * Real.sin (ang u y) := by
  set z : ℂ := ⟨inner ℝ y (perp u), inner ℝ y u⟩ with hz
  have hzn : ‖z‖ = ‖y‖ := by
    have h1 : ‖z‖ ^ 2 = ‖y‖ ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply, hz, norm_sq_basis hu y]
      ring
    exact sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _) |>.1 h1
  have hmod : ang u y = z.arg + (-toIcoDiv Real.two_pi_pos 0 z.arg : ℤ) * (2 * Real.pi) := by
    have h := toIcoMod_sub_self Real.two_pi_pos 0 z.arg
    change ang u y - z.arg = -toIcoDiv Real.two_pi_pos 0 z.arg • (2 * Real.pi) at h
    rw [zsmul_eq_mul] at h
    push_cast at h ⊢
    linarith
  rw [hmod, Real.cos_add_int_mul_two_pi, Real.sin_add_int_mul_two_pi, ← hzn]
  exact ⟨(Complex.norm_mul_cos_arg z).symm, (Complex.norm_mul_sin_arg z).symm⟩

lemma eq_polar_ang {u : Plane} (hu : ‖u‖ = 1) (y : Plane) :
    y = ‖y‖ • (Real.cos (ang u y) • perp u + Real.sin (ang u y) • u) := by
  obtain ⟨h1, h2⟩ := inner_ang hu y
  conv_lhs => rw [basis_expand hu y, h1, h2]
  module

lemma ang_eq_of_polar {u : Plane} (hu : ‖u‖ = 1) {r θ : ℝ} (hr : 0 < r)
    (hθ : θ ∈ Set.Ico 0 (2 * Real.pi)) {y : Plane}
    (hy : y = r • (Real.cos θ • perp u + Real.sin θ • u)) : ang u y = θ := by
  have hyn : ‖y‖ = r := by
    have hsq : ‖y‖ ^ 2 = r ^ 2 := by rw [hy, norm_polar hu]
    exact sq_eq_sq₀ (norm_nonneg _) hr.le |>.1 hsq
  have ha := inner_ang hu y
  rw [hyn] at ha
  have hb1 : inner ℝ y (perp u) = r * Real.cos θ := by
    rw [hy, real_inner_smul_left, inner_add_left, real_inner_smul_left, real_inner_smul_left,
      inner_perp_perp hu, inner_self_perp u]
    ring
  have hb2 : inner ℝ y u = r * Real.sin θ := by
    rw [hy, real_inner_smul_left, inner_add_left, real_inner_smul_left, real_inner_smul_left,
      inner_perp_self u, inner_self_eq_one hu]
    ring
  have hcos : Real.cos (ang u y) = Real.cos θ := by
    apply mul_left_cancel₀ hr.ne'
    linarith [ha.1, hb1]
  have hsin : Real.sin (ang u y) = Real.sin θ := by
    apply mul_left_cancel₀ hr.ne'
    linarith [ha.2, hb2]
  obtain ⟨k, hk⟩ := Real.Angle.angle_eq_iff_two_pi_dvd_sub.1 (Real.Angle.cos_sin_inj hcos hsin).symm
  have haI := ang_mem_Ico u y
  have hk0 : k = 0 := by
    by_contra hk0
    rcases Int.lt_or_gt_of_ne hk0 with hkneg | hkpos
    · have hk1 : (k : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hkneg
      have : 2 * Real.pi * (k : ℝ) ≤ -(2 * Real.pi) := by nlinarith [Real.pi_pos]
      linarith [haI.1, haI.2, hθ.1, hθ.2]
    · have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hkpos
      have : 2 * Real.pi ≤ 2 * Real.pi * (k : ℝ) := by nlinarith [Real.pi_pos]
      linarith [haI.1, haI.2, hθ.1, hθ.2]
  rw [hk0, Int.cast_zero, mul_zero] at hk
  linarith

lemma rotLin_polar {u : Plane} (φ r θ : ℝ) :
    rotLin φ (r • (Real.cos θ • perp u + Real.sin θ • u)) =
      r • (Real.cos (θ + φ) • perp u + Real.sin (θ + φ) • u) := by
  rw [map_smul, map_add, map_smul, map_smul, rotLin_perp, rotLin_unit]
  rw [Real.cos_add, Real.sin_add]
  module

lemma reflLin_polar {u : Plane} (hu : ‖u‖ = 1) (r θ : ℝ) :
    reflLin u hu (r • (Real.cos θ • perp u + Real.sin θ • u)) =
      r • (Real.cos (-θ) • perp u + Real.sin (-θ) • u) := by
  rw [map_smul, map_add, map_smul, map_smul, reflLin_perp u hu, reflLin_unit u hu,
    Real.cos_neg, Real.sin_neg]
  module

lemma interior_halfPlane {c w : Plane} (hw : w ≠ 0) :
    interior (halfPlane c w) = {p | 0 < inner ℝ (p - c) w} := by
  apply Set.Subset.antisymm
  · intro p hp
    have hp' : 0 ≤ inner ℝ (p - c) w := by
      have hp0 : p ∈ halfPlane c w := interior_subset hp
      exact hp0
    rcases hp'.lt_or_eq with h | h
    · exact h
    · exfalso
      obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 isOpen_interior p hp
      have hnw : 0 < ‖w‖ := norm_pos_iff.2 hw
      have hq : p - (ε / (2 * ‖w‖)) • w ∈ Metric.ball p ε := by
        rw [Metric.mem_ball, dist_eq_norm, sub_sub_cancel_left, norm_neg, norm_smul,
          Real.norm_eq_abs, abs_of_pos (by positivity),
          show ε / (2 * ‖w‖) * ‖w‖ = ε / 2 * (‖w‖ / ‖w‖) by ring, div_self hnw.ne', mul_one]
        linarith
      have hq' : 0 ≤ inner ℝ (p - (ε / (2 * ‖w‖)) • w - c) w := by
        have hq0 : p - (ε / (2 * ‖w‖)) • w ∈ halfPlane c w := interior_subset (hball hq)
        exact hq0
      have : p - (ε / (2 * ‖w‖)) • w - c = (p - c) - (ε / (2 * ‖w‖)) • w := by abel
      rw [this, inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq, ← h] at hq'
      have hpos : 0 < ε / (2 * ‖w‖) * ‖w‖ ^ 2 := by positivity
      linarith
  · refine interior_maximal (fun p (hp : 0 < inner ℝ (p - c) w) => hp.le) ?_
    exact isOpen_lt continuous_const (by fun_prop)

lemma sector_mem_iff {u : Plane} (hu : ‖u‖ = 1) {α : ℝ} (hα0 : 0 < α) (hαpi : α < Real.pi)
    {c x : Plane} (hx : x ≠ c) :
    (x ∈ halfPlane c u ∧ x ∈ halfPlane c (-rotLin α u)) ↔ ang u (x - c) ∈ Set.Icc 0 α := by
  set y := x - c
  have hy0 : 0 < ‖y‖ := norm_pos_iff.2 (sub_ne_zero.2 hx)
  set θ := ang u y
  have hθ := ang_mem_Ico u y
  have h1 : inner ℝ y u = ‖y‖ * Real.sin θ := (inner_ang hu y).2
  have h2 : inner ℝ y (-rotLin α u) = ‖y‖ * Real.sin (α - θ) := by
    rw [inner_neg_rotLin_unit, (inner_ang hu y).1, (inner_ang hu y).2, Real.sin_sub]
    ring
  change (0 ≤ inner ℝ y u ∧ 0 ≤ inner ℝ y (-rotLin α u)) ↔ θ ∈ Set.Icc 0 α
  rw [h1, h2]
  constructor
  · rintro ⟨hs1, hs2⟩
    have hs1' : 0 ≤ Real.sin θ := (mul_nonneg_iff_of_pos_left hy0).1 hs1
    have hs2' : 0 ≤ Real.sin (α - θ) := (mul_nonneg_iff_of_pos_left hy0).1 hs2
    have hle_pi : θ ≤ Real.pi := by
      by_contra h
      push Not at h
      have hneg : Real.sin (θ - 2 * Real.pi) < 0 :=
        Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [hθ.2]) (by linarith)
      have heq : Real.sin θ = Real.sin (θ - 2 * Real.pi) := by
        rw [← Real.sin_add_int_mul_two_pi (θ - 2 * Real.pi) 1]
        ring_nf
      linarith
    have hle_α : θ ≤ α := by
      by_contra h
      push Not at h
      have hneg : Real.sin (α - θ) < 0 :=
        Real.sin_neg_of_neg_of_neg_pi_lt (by linarith) (by linarith)
      linarith
    exact ⟨hθ.1, hle_α⟩
  · rintro ⟨h0, hα⟩
    exact ⟨mul_nonneg hy0.le (Real.sin_nonneg_of_nonneg_of_le_pi h0 (hα.trans hαpi.le)),
      mul_nonneg hy0.le (Real.sin_nonneg_of_nonneg_of_le_pi (sub_nonneg.2 hα) (by linarith))⟩

lemma interior_sector_iff {u : Plane} (hu : ‖u‖ = 1) {α : ℝ} (hα0 : 0 < α) (hαpi : α < Real.pi)
    {c x : Plane} :
    (x ∈ interior (halfPlane c u) ∧ x ∈ interior (halfPlane c (-rotLin α u))) ↔
      x ≠ c ∧ ang u (x - c) ∈ Set.Ioo 0 α := by
  have hu0 : u ≠ 0 := by intro h; rw [h, norm_zero] at hu; norm_num at hu
  have hru0 : -rotLin α u ≠ 0 := by
    intro h
    have : ‖-rotLin α u‖ = 1 := by rw [norm_neg, LinearIsometryEquiv.norm_map, hu]
    rw [h, norm_zero] at this; norm_num at this
  rw [interior_halfPlane hu0, interior_halfPlane hru0]
  simp only [Set.mem_ofPred_eq]
  constructor
  · rintro ⟨h1, h2⟩
    have hx : x ≠ c := by
      intro h; rw [h, sub_self, inner_zero_left] at h1; exact lt_irrefl 0 h1
    have hy0 : 0 < ‖x - c‖ := norm_pos_iff.2 (sub_ne_zero.2 hx)
    have h1' : 0 < Real.sin (ang u (x - c)) := by
      rw [(inner_ang hu (x - c)).2] at h1
      exact (mul_pos_iff_of_pos_left hy0).1 h1
    have h2' : 0 < Real.sin (α - ang u (x - c)) := by
      have h2eq : inner ℝ (x - c) (-rotLin α u) = ‖x - c‖ * Real.sin (α - ang u (x - c)) := by
        rw [inner_neg_rotLin_unit, (inner_ang hu (x - c)).1, (inner_ang hu (x - c)).2,
          Real.sin_sub]
        ring
      rw [h2eq] at h2
      exact (mul_pos_iff_of_pos_left hy0).1 h2
    have hIcc := (sector_mem_iff hu hα0 hαpi hx).1 ⟨h1.le, h2.le⟩
    refine ⟨hx, ?_, ?_⟩
    · refine lt_of_le_of_ne hIcc.1 fun h0 => ?_
      rw [← h0, Real.sin_zero] at h1'
      exact lt_irrefl 0 h1'
    · refine lt_of_le_of_ne hIcc.2 fun hα => ?_
      rw [hα, sub_self, Real.sin_zero] at h2'
      exact lt_irrefl 0 h2'
  · rintro ⟨hx, h0, hα⟩
    have hy0 : 0 < ‖x - c‖ := norm_pos_iff.2 (sub_ne_zero.2 hx)
    have hs1 : 0 < Real.sin (ang u (x - c)) :=
      Real.sin_pos_of_pos_of_lt_pi h0 (hα.trans hαpi)
    have hs2 : 0 < Real.sin (α - ang u (x - c)) :=
      Real.sin_pos_of_pos_of_lt_pi (sub_pos.2 hα) (by linarith)
    refine ⟨?_, ?_⟩
    · rw [(inner_ang hu (x - c)).2]; positivity
    · have h2eq : inner ℝ (x - c) (-rotLin α u) = ‖x - c‖ * Real.sin (α - ang u (x - c)) := by
        rw [inner_neg_rotLin_unit, (inner_ang hu (x - c)).1, (inner_ang hu (x - c)).2,
          Real.sin_sub]
        ring
      rw [h2eq]; positivity

lemma sector_interior_nonempty {K : Set Plane} (c : Plane) (hc : c ∈ interior K)
    {u : Plane} (hu : ‖u‖ = 1) {α : ℝ} (hα0 : 0 < α) (hαpi : α < Real.pi) :
    (interior (K ∩ halfPlane c u ∩ halfPlane c (-rotLin α u))).Nonempty := by
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 isOpen_interior c hc
  set z := c + (ε / 2) • (Real.cos (α / 2) • perp u + Real.sin (α / 2) • u) with hz
  have hzc : z - c = (ε / 2) • (Real.cos (α / 2) • perp u + Real.sin (α / 2) • u) := by
    rw [hz]; abel
  have hzn : ‖z - c‖ = ε / 2 := by
    have hsq : ‖z - c‖ ^ 2 = (ε / 2) ^ 2 := by rw [hzc, norm_polar hu]
    exact sq_eq_sq₀ (norm_nonneg _) (by positivity) |>.1 hsq
  have hzK : z ∈ interior K := hball (by rw [Metric.mem_ball, dist_eq_norm, hzn]; linarith)
  have hzx : z ≠ c := by
    intro h; rw [h, sub_self, norm_zero] at hzn; linarith
  have hza : ang u (z - c) = α / 2 :=
    ang_eq_of_polar hu (by positivity) ⟨by positivity, by linarith⟩ hzc
  have hzsec : z ∈ interior (halfPlane c u) ∧ z ∈ interior (halfPlane c (-rotLin α u)) :=
    (interior_sector_iff hu hα0 hαpi).2 ⟨hzx, by rw [hza]; constructor <;> linarith⟩
  rw [interior_inter, interior_inter]
  exact ⟨z, ⟨hzK, hzsec.1⟩, hzsec.2⟩

lemma rotEquiv_iter_image {K : Set Plane} {c : Plane} {θ : ℝ}
    (hrot : rot c θ '' K = K) (k : ℕ) : (rotEquiv c (k * θ)) '' K = K := by
  have : (rotEquiv c θ)^[k] '' K = K := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Function.iterate_succ', Set.image_comp, ih, rotEquiv_image_eq hrot]
  convert this using 2
  ext x
  rw [rotEquiv_iter]

lemma center_mem_halfPlane (c w : Plane) : c ∈ halfPlane c w := by
  simp [halfPlane]

lemma halfPlane_interior_nonempty_of_refl {K : Set Plane} (hKc : Convex ℝ K)
    (hKi : (interior K).Nonempty) (c u : Plane) (hu : ‖u‖ = 1)
    (hrefl : (fun x : Plane => x - (2 * inner ℝ (x - c) u) • u) '' K = K) :
    (interior (K ∩ halfPlane c u ∩ halfPlane c 0)).Nonempty := by
  have h0 : halfPlane c 0 = Set.univ := by ext x; simp [halfPlane]
  rw [h0, Set.inter_univ, interior_inter]
  obtain ⟨x0, hx0⟩ := hKi
  have hx1 : reflEquiv c u hu x0 ∈ interior K := by
    have himg : (reflEquiv c u hu) '' interior K = interior K := by
      have h1 := (reflEquiv c u hu).toHomeomorph.image_interior K
      rw [AffineIsometryEquiv.coe_toHomeomorph] at h1
      rw [h1]
      congr 1
      ext x
      constructor
      · rintro ⟨y, hy, rfl⟩
        rw [reflEquiv_apply, ← hrefl]
        exact ⟨y, hy, rfl⟩
      · intro hx
        refine ⟨reflEquiv c u hu x, ?_, reflEquiv_invol c u hu x⟩
        rw [reflEquiv_apply, ← hrefl]
        exact ⟨x, hx, rfl⟩
    rw [← himg]
    exact ⟨x0, hx0, rfl⟩
  set mid := (1 / 2 : ℝ) • x0 + (1 / 2 : ℝ) • reflEquiv c u hu x0
  have hmid : mid ∈ interior K :=
    hKc.interior hx0 hx1 (by positivity) (by positivity) (by norm_num)
  have hmid_eq : inner ℝ (mid - c) u = 0 := by
    have hmid' : mid - c = (1 / 2 : ℝ) • ((x0 - c) + (reflEquiv c u hu x0 - c)) := by
      simp only [mid]; module
    have hsub : inner ℝ ((x0 - c) - (2 * inner ℝ (x0 - c) u) • u) u = -inner ℝ (x0 - c) u := by
      rw [inner_sub_left, real_inner_smul_left, inner_self_eq_one hu]
      ring
    rw [hmid', reflEquiv_sub, real_inner_smul_left, inner_add_left]
    change (1 / 2 : ℝ) * (inner ℝ (x0 - c) u +
      inner ℝ ((x0 - c) - (2 * inner ℝ (x0 - c) u) • u) u) = 0
    rw [hsub]
    ring
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 isOpen_interior mid hmid
  set z := mid + (ε / 2) • u
  have hzK : z ∈ interior K := by
    apply hball
    have hzm : z - mid = (ε / 2) • u := by simp only [z]; abel
    rw [Metric.mem_ball, dist_eq_norm, hzm,
      norm_smul, hu, Real.norm_eq_abs, abs_of_pos (by positivity), mul_one]
    linarith
  have hu0 : u ≠ 0 := by intro h; rw [h, norm_zero] at hu; norm_num at hu
  have hzw : z ∈ interior (halfPlane c u) := by
    rw [interior_halfPlane hu0]
    have hzc : z - c = (mid - c) + (ε / 2) • u := by simp only [z]; abel
    change 0 < inner ℝ (z - c) u
    rw [hzc, inner_add_left, real_inner_smul_left, hmid_eq, inner_self_eq_one hu]
    linarith
  exact ⟨z, hzK, hzw⟩

theorem rot_tiling (K : Set Plane) (_hK : IsCompact K) (hKc : Convex ℝ K)
    (hKi : (interior K).Nonempty) (m : ℕ) (hm : 2 ≤ m) (c : Plane)
    (hrot : rot c (2 * Real.pi / m) '' K = K) :
    ∃ (w₁ w₂ : Plane) (g : Fin m → (Plane ≃ᵃⁱ[ℝ] Plane)),
      (interior (K ∩ halfPlane c w₁ ∩ halfPlane c w₂)).Nonempty ∧
      (⋃ i, g i '' (K ∩ halfPlane c w₁ ∩ halfPlane c w₂)) = K ∧
      ∀ i j, i ≠ j → Disjoint (interior (g i '' (K ∩ halfPlane c w₁ ∩ halfPlane c w₂)))
        (interior (g j '' (K ∩ halfPlane c w₁ ∩ halfPlane c w₂))) := by
  have hc : c ∈ interior K := rot_center_mem_interior hKc hKi hm c hrot
  have hcK : c ∈ K := interior_subset hc
  have hrot_iter : ∀ k : ℕ, (rotEquiv c (k * (2 * Real.pi / m))) '' K = K :=
    rotEquiv_iter_image hrot
  set u : Plane := WithLp.toLp 2 ![0, 1] with hu_def
  have hu : ‖u‖ = 1 := by
    have : ‖u‖ ^ 2 = 1 := by rw [norm_sq_eq]; simp [u]
    nlinarith [norm_nonneg u]
  have hu0 : u ≠ 0 := by intro h; rw [h, norm_zero] at hu; norm_num at hu
  by_cases hm2 : m = 2
  · subst hm2
    have hhalf : halfPlane c 0 = Set.univ := by ext x; simp [halfPlane]
    refine ⟨u, 0, fun i => rotEquiv c ((i : ℕ) * Real.pi), ?_, ?_, ?_⟩
    · rw [hhalf, Set.inter_univ, interior_inter, interior_halfPlane hu0]
      obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 isOpen_interior c hc
      refine ⟨c + (ε / 2) • u, hball ?_, ?_⟩
      · rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, hu,
          Real.norm_eq_abs, abs_of_pos (by positivity), mul_one]
        linarith
      · simp only [Set.mem_ofPred_eq, add_sub_cancel_left, real_inner_smul_left,
          inner_self_eq_one hu]
        linarith
    · rw [hhalf, Set.inter_univ]
      ext x; constructor
      · rintro ⟨_, ⟨i, rfl⟩, w, ⟨hwK, _⟩, rfl⟩
        have him := hrot_iter i
        have hpi : ((i : ℕ) : ℝ) * (2 * Real.pi / ((2 : ℕ) : ℝ)) = (i : ℕ) * Real.pi := by
          push_cast; ring
        rw [hpi] at him
        rw [← him]
        exact ⟨w, hwK, rfl⟩
      · intro hxK
        rcases le_total 0 (inner ℝ (x - c) u) with h | h
        · refine Set.mem_iUnion.2 ⟨0, x, ⟨hxK, h⟩, ?_⟩
          simp [rotEquiv_zero]
        · set w := rotEquiv c Real.pi x
          have hpi : ((1 : ℕ) : ℝ) * (2 * Real.pi / ((2 : ℕ) : ℝ)) = Real.pi := by norm_num
          have hwK : w ∈ K := by
            have := hrot_iter 1
            rw [hpi] at this
            rw [← this]
            exact ⟨x, hxK, rfl⟩
          have hwu : w ∈ halfPlane c u := by
            change 0 ≤ inner ℝ (w - c) u
            rw [show w = rotEquiv c Real.pi x from rfl, rotEquiv_sub, rotLin_pi, inner_neg_left]
            linarith
          refine Set.mem_iUnion.2 ⟨1, w, ⟨hwK, hwu⟩, ?_⟩
          simp only [Fin.val_one, Nat.cast_one, one_mul, w]
          rw [rotEquiv_add, show Real.pi + Real.pi = 2 * Real.pi by ring, rotEquiv_two_pi]
    · intro i j hij
      rw [hhalf, Set.inter_univ]
      have himg : ∀ k : Fin 2, interior (rotEquiv c ((k : ℕ) * Real.pi) '' (K ∩ halfPlane c u)) =
          rotEquiv c ((k : ℕ) * Real.pi) '' interior (K ∩ halfPlane c u) := fun k =>
        ((rotEquiv c ((k : ℕ) * Real.pi)).toHomeomorph.image_interior _).symm
      rw [himg i, himg j, Set.disjoint_left]
      rintro x ⟨a, ha, rfl⟩ ⟨b, hb, hbe⟩
      rw [interior_inter, interior_halfPlane hu0] at ha hb
      have h0eq : ∀ p, rotEquiv c ((0 : ℕ) * Real.pi) p = p := fun p => by
        simp [rotEquiv_zero]
      have h1sub : ∀ p, rotEquiv c ((1 : ℕ) * Real.pi) p - c = -(p - c) := fun p => by
        rw [Nat.cast_one, one_mul, rotEquiv_sub, rotLin_pi]
      fin_cases i <;> fin_cases j
      · exact absurd rfl hij
      · have hsub : a - c = -(b - c) := by
          have h2 := congrArg (fun z => z - c) hbe
          rw [h0eq] at h2
          rw [← h2, h1sub]
        have ha' : 0 < inner ℝ (a - c) u := ha.2
        have hb' : 0 < inner ℝ (b - c) u := hb.2
        rw [hsub, inner_neg_left] at ha'
        linarith
      · have hsub : b - c = -(a - c) := by
          have h2 := congrArg (fun z => z - c) hbe.symm
          rw [h0eq] at h2
          rw [← h2, h1sub]
        have ha' : 0 < inner ℝ (a - c) u := ha.2
        have hb' : 0 < inner ℝ (b - c) u := hb.2
        rw [hsub, inner_neg_left] at hb'
        linarith
      · exact absurd rfl hij
  · have hm3 : 3 ≤ m := by omega
    set α := 2 * Real.pi / m with hαdef
    have hα0 : 0 < α := by rw [hαdef]; positivity
    have hαpi : α < Real.pi := by
      rw [hαdef, div_lt_iff₀ (by positivity)]
      have : (3 : ℝ) ≤ m := by exact_mod_cast hm3
      nlinarith [Real.pi_pos]
    have hmα : (m : ℝ) * α = 2 * Real.pi := by
      rw [hαdef]
      have hm0 : (m : ℝ) ≠ 0 := by exact_mod_cast (by omega : m ≠ 0)
      field_simp
    refine ⟨u, -rotLin α u, fun i => rotEquiv c ((i : ℕ) * α),
      sector_interior_nonempty c hc hu hα0 hαpi, ?_, ?_⟩
    · ext x; constructor
      · rintro ⟨_, ⟨i, rfl⟩, w, ⟨⟨hwK, _⟩, _⟩, rfl⟩
        rw [← hrot_iter i]
        exact ⟨w, hwK, rfl⟩
      · intro hxK
        by_cases hxc : x = c
        · rw [hxc]
          refine Set.mem_iUnion.2 ⟨⟨0, by omega⟩, c, ⟨⟨hcK, center_mem_halfPlane _ _⟩,
            center_mem_halfPlane _ _⟩, ?_⟩
          simp [rotEquiv_zero]
        · set θ := ang u (x - c)
          have hθ := ang_mem_Ico u (x - c)
          set k : ℕ := ⌊θ / α⌋₊
          have hklt : k < m := by
            rw [Nat.floor_lt (div_nonneg hθ.1 hα0.le), div_lt_iff₀ hα0, hmα]
            exact hθ.2
          have hk1 : (k : ℝ) * α ≤ θ := by
            rw [← le_div_iff₀ hα0]
            exact Nat.floor_le (div_nonneg hθ.1 hα0.le)
          have hk2 : θ < (k + 1 : ℝ) * α := by
            rw [← div_lt_iff₀ hα0]
            exact Nat.lt_floor_add_one _
          set w := rotEquiv c (-(k * α)) x
          have hwK : w ∈ K := by
            have him := hrot_iter (m - k)
            have hmk : ((m - k : ℕ) : ℝ) * α = 2 * Real.pi - k * α := by
              rw [Nat.cast_sub hklt.le, sub_mul, hmα]
            have hweq : w = rotEquiv c (((m - k : ℕ) : ℝ) * α) x := by
              rw [hmk, show 2 * Real.pi - (k : ℝ) * α = -(k * α) + 2 * Real.pi by ring]
              rw [← rotEquiv_add, rotEquiv_two_pi]
            rw [hweq, ← him]
            exact ⟨x, hxK, rfl⟩
          have hwc : w ≠ c := by
            intro h
            have h1 := congrArg (rotEquiv c (k * α)) h
            rw [rotEquiv_add, add_neg_cancel, rotEquiv_zero, rotEquiv_center] at h1
            exact hxc h1
          have hwa : ang u (w - c) = θ - k * α := by
            have hwsub : w - c =
                ‖x - c‖ • (Real.cos (θ - k * α) • perp u + Real.sin (θ - k * α) • u) := by
              rw [rotEquiv_sub]
              conv_lhs => rw [eq_polar_ang hu (x - c)]
              rw [rotLin_polar, show θ + -(k * α) = θ - k * α by ring]
            exact ang_eq_of_polar hu (norm_pos_iff.2 (sub_ne_zero.2 hxc))
              ⟨by linarith, by linarith [hθ.2, show 0 ≤ (k : ℝ) * α by positivity]⟩ hwsub
          have hwsec : w ∈ halfPlane c u ∧ w ∈ halfPlane c (-rotLin α u) :=
            (sector_mem_iff hu hα0 hαpi hwc).2 (by rw [hwa]; constructor <;> linarith)
          refine Set.mem_iUnion.2 ⟨⟨k, hklt⟩, w, ⟨⟨hwK, hwsec.1⟩, hwsec.2⟩, ?_⟩
          show rotEquiv c ((k : ℕ) * α) (rotEquiv c (-(k * α)) x) = x
          rw [rotEquiv_add, add_neg_cancel, rotEquiv_zero]
    · intro i j hij
      have himg : ∀ q : Fin m,
          interior (rotEquiv c ((q : ℕ) * α) '' (K ∩ halfPlane c u ∩ halfPlane c (-rotLin α u))) =
          rotEquiv c ((q : ℕ) * α) '' interior (K ∩ halfPlane c u ∩ halfPlane c (-rotLin α u)) :=
        fun q => ((rotEquiv c ((q : ℕ) * α)).toHomeomorph.image_interior _).symm
      rw [himg i, himg j, Set.disjoint_left]
      have hIoo : ∀ q : Fin m, ∀ x ∈ rotEquiv c ((q : ℕ) * α) ''
          interior (K ∩ halfPlane c u ∩ halfPlane c (-rotLin α u)),
          x ≠ c ∧ ang u (x - c) ∈ Set.Ioo ((q : ℕ) * α) (((q : ℕ) + 1) * α) := by
        rintro q x ⟨w, hw, rfl⟩
        rw [interior_inter, interior_inter] at hw
        obtain ⟨hwc, hw0, hwα⟩ := (interior_sector_iff hu hα0 hαpi).1 ⟨hw.1.2, hw.2⟩
        have hx : rotEquiv c ((q : ℕ) * α) w ≠ c := by
          intro h
          have h1 := congrArg (rotEquiv c (-((q : ℕ) * α))) h
          rw [rotEquiv_add, neg_add_cancel, rotEquiv_zero, rotEquiv_center] at h1
          exact hwc h1
        have hxa : ang u (rotEquiv c ((q : ℕ) * α) w - c) = ang u (w - c) + (q : ℕ) * α := by
          have hsub : rotEquiv c ((q : ℕ) * α) w - c =
              ‖w - c‖ • (Real.cos (ang u (w - c) + (q : ℕ) * α) • perp u +
                Real.sin (ang u (w - c) + (q : ℕ) * α) • u) := by
            rw [rotEquiv_sub]
            conv_lhs => rw [eq_polar_ang hu (w - c)]
            rw [rotLin_polar]
          have hq1 : ((q : ℕ) : ℝ) + 1 ≤ m := by exact_mod_cast q.isLt
          have hup : ang u (w - c) + (q : ℕ) * α < 2 * Real.pi := by
            have : (((q : ℕ) : ℝ) + 1) * α ≤ m * α := by gcongr
            linarith
          exact ang_eq_of_polar hu (norm_pos_iff.2 (sub_ne_zero.2 hwc))
            ⟨by positivity, hup⟩ hsub
        refine ⟨hx, ?_⟩
        rw [hxa]
        constructor <;> linarith
      intro x hxi hxj
      obtain ⟨_, hi1, hi2⟩ := hIoo i x hxi
      obtain ⟨_, hj1, hj2⟩ := hIoo j x hxj
      rcases lt_or_gt_of_ne hij with h | h
      · have hle : ((i : ℕ) : ℝ) + 1 ≤ (j : ℕ) := by exact_mod_cast h
        have : (((i : ℕ) : ℝ) + 1) * α ≤ (j : ℕ) * α := by gcongr
        linarith
      · have hle : ((j : ℕ) : ℝ) + 1 ≤ (i : ℕ) := by exact_mod_cast h
        have : (((j : ℕ) : ℝ) + 1) * α ≤ (i : ℕ) * α := by gcongr
        linarith

theorem dihedral_tiling (K : Set Plane) (_hK : IsCompact K) (hKc : Convex ℝ K)
    (hKi : (interior K).Nonempty) (m : ℕ) (hm : 1 ≤ m) (c u : Plane) (hu : ‖u‖ = 1)
    (hrefl : (fun x : Plane => x - (2 * inner ℝ (x - c) u) • u) '' K = K)
    (hrot : rot c (2 * Real.pi / m) '' K = K) :
    ∃ (w₁ w₂ : Plane) (g : Fin (2 * m) → (Plane ≃ᵃⁱ[ℝ] Plane)),
      (interior (K ∩ halfPlane c w₁ ∩ halfPlane c w₂)).Nonempty ∧
      (⋃ i, g i '' (K ∩ halfPlane c w₁ ∩ halfPlane c w₂)) = K ∧
      ∀ i j, i ≠ j → Disjoint (interior (g i '' (K ∩ halfPlane c w₁ ∩ halfPlane c w₂)))
        (interior (g j '' (K ∩ halfPlane c w₁ ∩ halfPlane c w₂))) := by
  have hu0 : u ≠ 0 := by intro h; rw [h, norm_zero] at hu; norm_num at hu
  have hrefl_img : (reflEquiv c u hu) '' K = K := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      rw [reflEquiv_apply, ← hrefl]
      exact ⟨y, hy, rfl⟩
    · intro hx
      refine ⟨reflEquiv c u hu x, ?_, reflEquiv_invol c u hu x⟩
      rw [reflEquiv_apply, ← hrefl]
      exact ⟨x, hx, rfl⟩
  by_cases hm1 : m = 1
  · subst hm1
    have hhalf : halfPlane c 0 = Set.univ := by ext x; simp [halfPlane]
    let g : Fin (2 * 1) → (Plane ≃ᵃⁱ[ℝ] Plane) :=
      fun i => if i.val = 0 then AffineIsometryEquiv.refl ℝ Plane else reflEquiv c u hu
    refine ⟨u, 0, g, halfPlane_interior_nonempty_of_refl hKc hKi c u hu hrefl, ?_, ?_⟩
    · rw [hhalf, Set.inter_univ]
      ext x; constructor
      · rintro ⟨_, ⟨i, rfl⟩, w, ⟨hwK, _⟩, rfl⟩
        fin_cases i
        · simpa [g] using hwK
        · rw [← hrefl_img]
          exact ⟨w, hwK, rfl⟩
      · intro hxK
        rcases le_total 0 (inner ℝ (x - c) u) with h | h
        · refine Set.mem_iUnion.2 ⟨0, x, ⟨hxK, h⟩, ?_⟩
          simp [g]
        · set w := reflEquiv c u hu x
          have hwK : w ∈ K := by rw [← hrefl_img]; exact ⟨x, hxK, rfl⟩
          have hwu : w ∈ halfPlane c u := by
            change 0 ≤ inner ℝ (w - c) u
            rw [show w = reflEquiv c u hu x from rfl, reflEquiv_sub]
            change 0 ≤ inner ℝ ((x - c) - (2 * inner ℝ (x - c) u) • u) u
            rw [inner_sub_left, real_inner_smul_left, inner_self_eq_one hu]
            linarith
          refine Set.mem_iUnion.2 ⟨1, w, ⟨hwK, hwu⟩, ?_⟩
          show g 1 (reflEquiv c u hu x) = x
          simp only [g, Fin.val_one, Nat.one_ne_zero, ↓reduceIte, reflEquiv_invol]
    · intro i j hij
      rw [hhalf, Set.inter_univ]
      have himg : ∀ q : Fin (2 * 1), interior (g q '' (K ∩ halfPlane c u)) =
          g q '' interior (K ∩ halfPlane c u) := fun q =>
        ((g q).toHomeomorph.image_interior _).symm
      rw [himg i, himg j, Set.disjoint_left]
      rintro x ⟨a, ha, rfl⟩ ⟨b, hb, hbe⟩
      rw [interior_inter, interior_halfPlane hu0] at ha hb
      have hrefl_inner : ∀ p, inner ℝ (reflEquiv c u hu p - c) u = -inner ℝ (p - c) u := by
        intro p
        rw [reflEquiv_sub]
        change inner ℝ ((p - c) - (2 * inner ℝ (p - c) u) • u) u = -inner ℝ (p - c) u
        rw [inner_sub_left, real_inner_smul_left, inner_self_eq_one hu]
        ring
      fin_cases i <;> fin_cases j
      · exact absurd rfl hij
      · have h1 := congrArg (fun p => inner ℝ (p - c) u) hbe
        have hg0 : g 0 a = a := by simp [g]
        have hg1 : g 1 b = reflEquiv c u hu b := by simp [g]
        change inner ℝ (g 1 b - c) u = inner ℝ (g 0 a - c) u at h1
        rw [hg0, hg1, hrefl_inner] at h1
        have ha' : 0 < inner ℝ (a - c) u := ha.2
        have hb' : 0 < inner ℝ (b - c) u := hb.2
        linarith
      · have h1 := congrArg (fun p => inner ℝ (p - c) u) hbe
        have hg0 : g 0 b = b := by simp [g]
        have hg1 : g 1 a = reflEquiv c u hu a := by simp [g]
        change inner ℝ (g 0 b - c) u = inner ℝ (g 1 a - c) u at h1
        rw [hg0, hg1, hrefl_inner] at h1
        have ha' : 0 < inner ℝ (a - c) u := ha.2
        have hb' : 0 < inner ℝ (b - c) u := hb.2
        linarith
      · exact absurd rfl hij
  · have hm2 : 2 ≤ m := by omega
    have hc : c ∈ interior K := rot_center_mem_interior hKc hKi hm2 c hrot
    have hcK : c ∈ K := interior_subset hc
    have hrot_iter : ∀ k : ℕ, (rotEquiv c (k * (2 * Real.pi / m))) '' K = K :=
      rotEquiv_iter_image hrot
    set α := Real.pi / m with hαdef
    have hα0 : 0 < α := by rw [hαdef]; positivity
    have hαpi : α < Real.pi := by
      rw [hαdef, div_lt_iff₀ (by positivity)]
      have : (2 : ℝ) ≤ m := by exact_mod_cast hm2
      nlinarith [Real.pi_pos]
    have h2α : 2 * α = 2 * Real.pi / m := by rw [hαdef]; ring
    have hm2α : ((2 * m : ℕ) : ℝ) * α = 2 * Real.pi := by
      rw [hαdef]
      have hm0 : (m : ℝ) ≠ 0 := by exact_mod_cast (by omega : m ≠ 0)
      push_cast; field_simp
    let g : Fin (2 * m) → (Plane ≃ᵃⁱ[ℝ] Plane) := fun i =>
      if i.val % 2 = 0 then rotEquiv c (((i.val / 2 : ℕ) : ℝ) * (2 * α))
      else (reflEquiv c u hu).trans (rotEquiv c ((((i.val / 2 + 1 : ℕ) : ℝ)) * (2 * α)))
    refine ⟨u, -rotLin α u, g, sector_interior_nonempty c hc hu hα0 hαpi, ?_, ?_⟩
    · ext x; constructor
      · rintro ⟨_, ⟨i, rfl⟩, w, ⟨⟨hwK, _⟩, _⟩, rfl⟩
        simp only [g]
        split_ifs
        · rw [h2α, ← hrot_iter (i.val / 2)]
          exact ⟨w, hwK, rfl⟩
        · rw [AffineIsometryEquiv.coe_trans, Function.comp_apply, h2α]
          have hw' : reflEquiv c u hu w ∈ K := by rw [← hrefl_img]; exact ⟨w, hwK, rfl⟩
          rw [← hrot_iter (i.val / 2 + 1)]
          exact ⟨_, hw', rfl⟩
      · intro hxK
        by_cases hxc : x = c
        · rw [hxc]
          refine Set.mem_iUnion.2 ⟨⟨0, by omega⟩, c, ⟨⟨hcK, center_mem_halfPlane _ _⟩,
            center_mem_halfPlane _ _⟩, ?_⟩
          simp [g, rotEquiv_zero]
        · set θ := ang u (x - c)
          have hθ := ang_mem_Ico u (x - c)
          set q : ℕ := ⌊θ / α⌋₊
          have hqlt : q < 2 * m := by
            rw [Nat.floor_lt (div_nonneg hθ.1 hα0.le), div_lt_iff₀ hα0, hm2α]
            exact hθ.2
          have hq1 : (q : ℝ) * α ≤ θ := by
            rw [← le_div_iff₀ hα0]
            exact Nat.floor_le (div_nonneg hθ.1 hα0.le)
          have hq2 : θ < (q + 1 : ℝ) * α := by
            rw [← div_lt_iff₀ hα0]
            exact Nat.lt_floor_add_one _
          by_cases hqp : q % 2 = 0
          · set k := q / 2
            have hqk : q = 2 * k := by omega
            have hkm : k ≤ m := by omega
            set w := rotEquiv c (-(k * (2 * α))) x
            have hwK : w ∈ K := by
              have him := hrot_iter (m - k)
              have hmk : ((m - k : ℕ) : ℝ) * (2 * Real.pi / m) = 2 * Real.pi - k * (2 * α) := by
                rw [Nat.cast_sub hkm, sub_mul, ← h2α]
                have hm0 : (m : ℝ) ≠ 0 := by exact_mod_cast (by omega : m ≠ 0)
                have : (m : ℝ) * (2 * α) = 2 * Real.pi := by rw [hαdef]; field_simp
                linarith
              have hweq : w = rotEquiv c (((m - k : ℕ) : ℝ) * (2 * Real.pi / m)) x := by
                rw [hmk, show 2 * Real.pi - (k : ℝ) * (2 * α) = -(k * (2 * α)) + 2 * Real.pi by ring]
                rw [← rotEquiv_add, rotEquiv_two_pi]
              rw [hweq, ← him]
              exact ⟨x, hxK, rfl⟩
            have hwc : w ≠ c := by
              intro h
              have h1 := congrArg (rotEquiv c (k * (2 * α))) h
              rw [rotEquiv_add, add_neg_cancel, rotEquiv_zero, rotEquiv_center] at h1
              exact hxc h1
            have hwa : ang u (w - c) = θ - q * α := by
              have hwsub : w - c =
                  ‖x - c‖ • (Real.cos (θ - q * α) • perp u + Real.sin (θ - q * α) • u) := by
                rw [rotEquiv_sub]
                conv_lhs => rw [eq_polar_ang hu (x - c)]
                rw [rotLin_polar]
                have : (q : ℝ) = 2 * k := by exact_mod_cast hqk
                rw [this, show θ + -(k * (2 * α)) = θ - 2 * ↑k * α by ring]
              exact ang_eq_of_polar hu (norm_pos_iff.2 (sub_ne_zero.2 hxc))
                ⟨by linarith, by linarith [hθ.2, show 0 ≤ (q : ℝ) * α by positivity]⟩ hwsub
            have hwsec : w ∈ halfPlane c u ∧ w ∈ halfPlane c (-rotLin α u) :=
              (sector_mem_iff hu hα0 hαpi hwc).2 (by rw [hwa]; constructor <;> linarith)
            refine Set.mem_iUnion.2 ⟨⟨q, hqlt⟩, w, ⟨⟨hwK, hwsec.1⟩, hwsec.2⟩, ?_⟩
            have hgq : g ⟨q, hqlt⟩ w = rotEquiv c ((k : ℝ) * (2 * α)) w := by
              simp [g, hqp, k]
            rw [hgq]
            show rotEquiv c ((k : ℝ) * (2 * α)) (rotEquiv c (-((k : ℝ) * (2 * α))) x) = x
            rw [rotEquiv_add, add_neg_cancel, rotEquiv_zero]
          · set k := q / 2
            have hqk : q = 2 * k + 1 := by omega
            have hkm : k + 1 ≤ m := by omega
            set y := rotEquiv c (-(((k + 1 : ℕ) : ℝ) * (2 * α))) x
            set w := reflEquiv c u hu y
            have hyK : y ∈ K := by
              have him := hrot_iter (m - (k + 1))
              have hmk : ((m - (k + 1) : ℕ) : ℝ) * (2 * Real.pi / m) =
                  2 * Real.pi - ((k + 1 : ℕ) : ℝ) * (2 * α) := by
                rw [Nat.cast_sub hkm, sub_mul, ← h2α]
                have hm0 : (m : ℝ) ≠ 0 := by exact_mod_cast (by omega : m ≠ 0)
                have : (m : ℝ) * (2 * α) = 2 * Real.pi := by rw [hαdef]; field_simp
                linarith
              have hyeq : y = rotEquiv c (((m - (k + 1) : ℕ) : ℝ) * (2 * Real.pi / m)) x := by
                rw [hmk, show 2 * Real.pi - ((k + 1 : ℕ) : ℝ) * (2 * α) =
                  -(((k + 1 : ℕ) : ℝ) * (2 * α)) + 2 * Real.pi by ring]
                rw [← rotEquiv_add, rotEquiv_two_pi]
              rw [hyeq, ← him]
              exact ⟨x, hxK, rfl⟩
            have hwK : w ∈ K := by rw [← hrefl_img]; exact ⟨y, hyK, rfl⟩
            have hwc : w ≠ c := by
              intro h
              have h1 := congrArg (reflEquiv c u hu) h
              have h2 : reflEquiv c u hu w = y := reflEquiv_invol c u hu y
              have h3 : reflEquiv c u hu c = c := by simp [reflEquiv_apply]
              rw [h2, h3] at h1
              have h4 := congrArg (rotEquiv c (((k + 1 : ℕ) : ℝ) * (2 * α))) h1
              rw [rotEquiv_add, add_neg_cancel, rotEquiv_zero, rotEquiv_center] at h4
              exact hxc h4
            have hwa : ang u (w - c) = ((q : ℝ) + 1) * α - θ := by
              have hqr : ((q : ℝ) + 1) * α = ((k + 1 : ℕ) : ℝ) * (2 * α) := by
                have : (q : ℝ) = 2 * k + 1 := by exact_mod_cast hqk
                push_cast; rw [this]; ring
              have hwsub : w - c =
                  ‖x - c‖ • (Real.cos (((q : ℝ) + 1) * α - θ) • perp u +
                    Real.sin (((q : ℝ) + 1) * α - θ) • u) := by
                rw [reflEquiv_sub, rotEquiv_sub]
                conv_lhs => rw [eq_polar_ang hu (x - c)]
                rw [rotLin_polar, reflLin_polar hu]
                have harg : -(θ + -(((k + 1 : ℕ) : ℝ) * (2 * α))) = ((q : ℝ) + 1) * α - θ := by
                  rw [← hqr]; ring
                rw [harg]
              exact ang_eq_of_polar hu (norm_pos_iff.2 (sub_ne_zero.2 hxc))
                ⟨by linarith, by linarith [hαpi]⟩ hwsub
            have hwsec : w ∈ halfPlane c u ∧ w ∈ halfPlane c (-rotLin α u) :=
              (sector_mem_iff hu hα0 hαpi hwc).2 (by rw [hwa]; constructor <;> linarith)
            refine Set.mem_iUnion.2 ⟨⟨q, hqlt⟩, w, ⟨⟨hwK, hwsec.1⟩, hwsec.2⟩, ?_⟩
            have hgq : g ⟨q, hqlt⟩ w =
                rotEquiv c (((k + 1 : ℕ) : ℝ) * (2 * α)) (reflEquiv c u hu w) := by
              simp [g, hqp, k]
            rw [hgq]
            show rotEquiv c (((k + 1 : ℕ) : ℝ) * (2 * α)) (reflEquiv c u hu (reflEquiv c u hu y)) = x
            rw [reflEquiv_invol]
            show rotEquiv c (((k + 1 : ℕ) : ℝ) * (2 * α))
              (rotEquiv c (-(((k + 1 : ℕ) : ℝ) * (2 * α))) x) = x
            rw [rotEquiv_add, add_neg_cancel, rotEquiv_zero]
    · intro i j hij
      have himg : ∀ q : Fin (2 * m),
          interior (g q '' (K ∩ halfPlane c u ∩ halfPlane c (-rotLin α u))) =
          g q '' interior (K ∩ halfPlane c u ∩ halfPlane c (-rotLin α u)) := fun q =>
        ((g q).toHomeomorph.image_interior _).symm
      rw [himg i, himg j, Set.disjoint_left]
      have hIoo : ∀ q : Fin (2 * m), ∀ x ∈ g q ''
          interior (K ∩ halfPlane c u ∩ halfPlane c (-rotLin α u)),
          x ≠ c ∧ ang u (x - c) ∈ Set.Ioo ((q : ℕ) * α) (((q : ℕ) + 1) * α) := by
        rintro q x ⟨w, hw, rfl⟩
        rw [interior_inter, interior_inter] at hw
        obtain ⟨hwc, hw0, hwα⟩ := (interior_sector_iff hu hα0 hαpi).1 ⟨hw.1.2, hw.2⟩
        have hq1 : ((q : ℕ) : ℝ) + 1 ≤ ((2 * m : ℕ) : ℝ) := by exact_mod_cast q.isLt
        have hbound : (((q : ℕ) : ℝ) + 1) * α ≤ 2 * Real.pi := by
          have : (((q : ℕ) : ℝ) + 1) * α ≤ ((2 * m : ℕ) : ℝ) * α := by gcongr
          linarith [hm2α]
        by_cases hqp : q.val % 2 = 0
        · have hqk : (q.val : ℝ) = 2 * (q.val / 2 : ℕ) := by
            have : q.val = 2 * (q.val / 2) := by omega
            exact_mod_cast this
          have hgx : g q w = rotEquiv c (((q.val / 2 : ℕ) : ℝ) * (2 * α)) w := by
            simp [g, hqp]
          rw [hgx]
          have hx : rotEquiv c (((q.val / 2 : ℕ) : ℝ) * (2 * α)) w ≠ c := by
            intro h
            have h1 := congrArg (rotEquiv c (-(((q.val / 2 : ℕ) : ℝ) * (2 * α)))) h
            rw [rotEquiv_add, neg_add_cancel, rotEquiv_zero, rotEquiv_center] at h1
            exact hwc h1
          have hxa : ang u (rotEquiv c (((q.val / 2 : ℕ) : ℝ) * (2 * α)) w - c) =
              ang u (w - c) + (q : ℕ) * α := by
            have hsub : rotEquiv c (((q.val / 2 : ℕ) : ℝ) * (2 * α)) w - c =
                ‖w - c‖ • (Real.cos (ang u (w - c) + (q : ℕ) * α) • perp u +
                  Real.sin (ang u (w - c) + (q : ℕ) * α) • u) := by
              rw [rotEquiv_sub]
              conv_lhs => rw [eq_polar_ang hu (w - c)]
              rw [rotLin_polar,
                show ang u (w - c) + ((q.val / 2 : ℕ) : ℝ) * (2 * α) =
                  ang u (w - c) + ((q : ℕ) : ℝ) * α by
                    calc ang u (w - c) + ((q.val / 2 : ℕ) : ℝ) * (2 * α)
                        = ang u (w - c) + (2 * ((q.val / 2 : ℕ) : ℝ)) * α := by ring
                      _ = ang u (w - c) + ((q : ℕ) : ℝ) * α := by rw [← hqk]]
            exact ang_eq_of_polar hu (norm_pos_iff.2 (sub_ne_zero.2 hwc))
              ⟨by positivity, by linarith⟩ hsub
          refine ⟨hx, ?_⟩
          rw [hxa]
          constructor <;> linarith
        · have hqk : (q.val : ℝ) + 1 = 2 * ((q.val / 2 + 1 : ℕ) : ℝ) := by
            have : q.val + 1 = 2 * (q.val / 2 + 1) := by omega
            exact_mod_cast this
          have hgx : g q w =
              rotEquiv c (((q.val / 2 + 1 : ℕ) : ℝ) * (2 * α)) (reflEquiv c u hu w) := by
            simp [g, hqp]
          rw [hgx]
          have hwc' : reflEquiv c u hu w ≠ c := by
            intro h
            have h1 := congrArg (reflEquiv c u hu) h
            have h2 : reflEquiv c u hu (reflEquiv c u hu w) = w := reflEquiv_invol c u hu w
            have h3 : reflEquiv c u hu c = c := by simp [reflEquiv_apply]
            rw [h2, h3] at h1
            exact hwc h1
          have hx : rotEquiv c (((q.val / 2 + 1 : ℕ) : ℝ) * (2 * α)) (reflEquiv c u hu w) ≠ c := by
            intro h
            have h1 := congrArg (rotEquiv c (-(((q.val / 2 + 1 : ℕ) : ℝ) * (2 * α)))) h
            rw [rotEquiv_add, neg_add_cancel, rotEquiv_zero, rotEquiv_center] at h1
            exact hwc' h1
          have hxa : ang u (rotEquiv c (((q.val / 2 + 1 : ℕ) : ℝ) * (2 * α))
              (reflEquiv c u hu w) - c) = (((q : ℕ) : ℝ) + 1) * α - ang u (w - c) := by
            have hsub : rotEquiv c (((q.val / 2 + 1 : ℕ) : ℝ) * (2 * α))
                (reflEquiv c u hu w) - c =
                ‖w - c‖ • (Real.cos ((((q : ℕ) : ℝ) + 1) * α - ang u (w - c)) • perp u +
                  Real.sin ((((q : ℕ) : ℝ) + 1) * α - ang u (w - c)) • u) := by
              rw [rotEquiv_sub, reflEquiv_sub]
              conv_lhs => rw [eq_polar_ang hu (w - c)]
              rw [reflLin_polar hu, rotLin_polar,
                show -ang u (w - c) + ((q.val / 2 + 1 : ℕ) : ℝ) * (2 * α) =
                  (((q : ℕ) : ℝ) + 1) * α - ang u (w - c) by
                    calc -ang u (w - c) + ((q.val / 2 + 1 : ℕ) : ℝ) * (2 * α)
                        = (2 * ((q.val / 2 + 1 : ℕ) : ℝ)) * α - ang u (w - c) := by ring
                      _ = (((q : ℕ) : ℝ) + 1) * α - ang u (w - c) := by rw [← hqk]]
            have hq0 : (0 : ℝ) ≤ (q : ℕ) := Nat.cast_nonneg _
            exact ang_eq_of_polar hu (norm_pos_iff.2 (sub_ne_zero.2 hwc))
              ⟨by nlinarith, by linarith⟩ hsub
          refine ⟨hx, ?_⟩
          rw [hxa]
          constructor <;> linarith
      intro x hxi hxj
      obtain ⟨_, hi1, hi2⟩ := hIoo i x hxi
      obtain ⟨_, hj1, hj2⟩ := hIoo j x hxj
      rcases lt_or_gt_of_ne hij with h | h
      · have hle : ((i : ℕ) : ℝ) + 1 ≤ (j : ℕ) := by exact_mod_cast h
        have : (((i : ℕ) : ℝ) + 1) * α ≤ (j : ℕ) * α := by gcongr
        linarith
      · have hle : ((j : ℕ) : ℝ) + 1 ≤ (i : ℕ) := by exact_mod_cast h
        have : (((j : ℕ) : ℝ) + 1) * α ≤ (i : ℕ) * α := by gcongr
        linarith


/-! ### Glue to H1 -/

lemma affineIso_preserves_volume (e : Plane ≃ᵃⁱ[ℝ] Plane) {s : Set Plane} (hs : MeasurableSet s) :
    volume (e '' s) = volume s := by
  let L := e.linearIsometryEquiv
  have heq : e '' s = (fun y : Plane => e 0 + y) '' (L '' s) := by
    ext y; constructor
    · rintro ⟨x, hx, rfl⟩
      refine ⟨L x, ⟨x, hx, rfl⟩, ?_⟩
      have hv := e.map_vadd 0 x
      rw [vadd_eq_add, add_zero] at hv
      rw [hv, vadd_eq_add, add_comm]
    · rintro ⟨y, ⟨x, hx, rfl⟩, rfl⟩
      refine ⟨x, hx, ?_⟩
      have hv := e.map_vadd 0 x
      rw [vadd_eq_add, add_zero] at hv
      rw [hv, vadd_eq_add, add_comm]
  rw [heq, Set.image_add_left, measure_preimage_add,
    show (L : Plane → Plane) '' s = L.toEquiv.symm ⁻¹' s from L.toEquiv.image_eq_preimage_symm s]
  exact L.symm.measurePreserving.measure_preimage hs.nullMeasurableSet

lemma affineIso_preserves_perimeter (e : Plane ≃ᵃⁱ[ℝ] Plane) (s : Set Plane) :
    perimeter (e '' s) = perimeter s := by
  unfold perimeter
  rw [← e.coe_toHomeomorph, ← e.toHomeomorph.image_frontier,
    AffineIsometryEquiv.coe_toHomeomorph, e.isometry.hausdorffMeasure_image (Or.inl zero_le_one)]

lemma convex_halfPlane (c w : Plane) : Convex ℝ (halfPlane c w) := by
  intro x hx y hy a b ha hb hab
  change 0 ≤ inner ℝ (a • x + b • y - c) w
  have hsub : a • x + b • y - c = a • (x - c) + b • (y - c) := by
    obtain rfl : b = 1 - a := by linarith
    module
  rw [hsub, inner_add_left, real_inner_smul_left, real_inner_smul_left]
  have hx' : 0 ≤ inner ℝ (x - c) w := hx
  have hy' : 0 ≤ inner ℝ (y - c) w := hy
  positivity

lemma isClosed_halfPlane (c w : Plane) : IsClosed (halfPlane c w) :=
  isClosed_le continuous_const (by fun_prop)

lemma fair_from_tiling {K : Set Plane} {k : ℕ} (W : Set Plane)
    (hWc : IsCompact W) (hWcv : Convex ℝ W) (g : Fin k → (Plane ≃ᵃⁱ[ℝ] Plane))
    (hcov : (⋃ i, g i '' W) = K)
    (hdisj : ∀ i j, i ≠ j → Disjoint (interior (g i '' W)) (interior (g j '' W))) :
    ∃ Q : Fin k → Set Plane, IsFair K k Q := by
  refine ⟨fun i => g i '' W, ?_, hdisj, hcov, ?_, ?_⟩
  · intro i
    exact ⟨hWc.image (g i).continuous, hWcv.affine_image (g i).toAffineEquiv.toAffineMap⟩
  · intro i j
    rw [affineIso_preserves_volume (g i) hWc.isClosed.measurableSet,
      affineIso_preserves_volume (g j) hWc.isClosed.measurableSet]
  · intro i j
    rw [affineIso_preserves_perimeter (g i), affineIso_preserves_perimeter (g j)]

lemma fair_two_from_tiling {K : Set Plane} {k : ℕ} (W : Set Plane)
    (hWc : IsCompact W) (hWcv : Convex ℝ W) (hWi : (interior W).Nonempty)
    (hWp : perimeter W ≠ ⊤) (g : Fin k → (Plane ≃ᵃⁱ[ℝ] Plane))
    (hcov : (⋃ i, g i '' W) = K)
    (hdisj : ∀ i j, i ≠ j → Disjoint (interior (g i '' W)) (interior (g j '' W))) :
    ∃ Q : Fin (2 * k) → Set Plane, IsFair K (2 * k) Q := by
  obtain ⟨P, hPc, hPdisj, hPun, hPvol, hPper⟩ := fair_two W hWc hWcv hWi hWp
  let idxEquiv : Fin (2 * k) ≃ Fin k × Fin 2 :=
    (finCongr (mul_comm 2 k)).trans finProdFinEquiv.symm
  refine ⟨fun q => g (idxEquiv q).1 '' P (idxEquiv q).2, ?_, ?_, ?_, ?_, ?_⟩
  · intro q
    exact ⟨(hPc _).1.image (g _).continuous,
      (hPc _).2.affine_image (g _).toAffineEquiv.toAffineMap⟩
  · intro q₁ q₂ hq
    have hne : idxEquiv q₁ ≠ idxEquiv q₂ := fun h => hq (idxEquiv.injective h)
    set i₁ := (idxEquiv q₁).1
    set j₁ := (idxEquiv q₁).2
    set i₂ := (idxEquiv q₂).1
    set j₂ := (idxEquiv q₂).2
    have himg : ∀ i j, interior (g i '' P j) = g i '' interior (P j) := fun i j => by
      have h1 := (g i).toHomeomorph.image_interior (P j)
      rw [AffineIsometryEquiv.coe_toHomeomorph] at h1
      exact h1.symm
    rw [himg, himg]
    change Disjoint (g i₁ '' interior (P j₁)) (g i₂ '' interior (P j₂))
    by_cases hi : i₁ = i₂
    · have hj : j₁ ≠ j₂ := by
        intro h
        exact hne (Prod.ext hi h)
      rw [hi, Set.disjoint_image_iff (g i₂).injective]
      exact hPdisj j₁ j₂ hj
    · have hsub1 : g i₁ '' interior (P j₁) ⊆ interior (g i₁ '' W) := by
        have h1 := (g i₁).toHomeomorph.image_interior W
        rw [AffineIsometryEquiv.coe_toHomeomorph] at h1
        rw [← h1]
        exact Set.image_mono (interior_mono (hPun ▸ Set.subset_iUnion P j₁))
      have hsub2 : g i₂ '' interior (P j₂) ⊆ interior (g i₂ '' W) := by
        have h1 := (g i₂).toHomeomorph.image_interior W
        rw [AffineIsometryEquiv.coe_toHomeomorph] at h1
        rw [← h1]
        exact Set.image_mono (interior_mono (hPun ▸ Set.subset_iUnion P j₂))
      exact (hdisj i₁ i₂ hi).mono hsub1 hsub2
  · ext x; constructor
    · rintro ⟨_, ⟨q, rfl⟩, w, hw, rfl⟩
      rw [← hcov]
      exact Set.mem_iUnion.2 ⟨(idxEquiv q).1, w, hPun ▸ Set.mem_iUnion.2 ⟨_, hw⟩, rfl⟩
    · intro hx
      rw [← hcov] at hx
      obtain ⟨i, w, hw, rfl⟩ := Set.mem_iUnion.1 hx
      rw [← hPun] at hw
      obtain ⟨j, hj⟩ := Set.mem_iUnion.1 hw
      refine Set.mem_iUnion.2 ⟨idxEquiv.symm (i, j), ?_⟩
      simp only [Equiv.apply_symm_apply]
      exact ⟨w, hj, rfl⟩
  · intro q₁ q₂
    rw [affineIso_preserves_volume (g _) (hPc _).1.isClosed.measurableSet,
      affineIso_preserves_volume (g _) (hPc _).1.isClosed.measurableSet]
    exact hPvol _ _
  · intro q₁ q₂
    rw [affineIso_preserves_perimeter (g _), affineIso_preserves_perimeter (g _)]
    exact hPper _ _

theorem main : OMA.R_opg_textbf_convex_fair_partitions_of_convex_polygons_R1.H1 := by
  intro S hS n hn hcase
  set K := convexHull ℝ (S : Set Plane) with hKdef
  have hKc : IsCompact K := S.finite_toSet.isCompact_convexHull ℝ
  have hKcv : Convex ℝ K := convex_convexHull ℝ (S : Set Plane)
  have hKp : perimeter K ≠ ⊤ := perimeter_convexHull_ne_top S
  rcases hcase with hn2 | hpara | hrot | hdih
  · have hn12 : n = 1 ∨ n = 2 := by omega
    rcases hn12 with rfl | rfl
    · refine ⟨fun _ => K, fun _ => ⟨hKc, hKcv⟩, ?_, Set.iUnion_const K, ?_, ?_⟩
      · intro i j hij; exact absurd (Subsingleton.elim i j) hij
      · intro i j; rw [Subsingleton.elim i j]
      · intro i j; rw [Subsingleton.elim i j]
    · exact fair_two K hKc hKcv hS hKp
  · obtain ⟨c, u, v, huv, hKeq⟩ := hpara
    obtain ⟨F, g, hFc, hFcv, hcov, hdisj⟩ := para_tiling c u v huv n hn
    exact fair_from_tiling F hFc hFcv g (hcov.trans hKeq.symm) hdisj
  · obtain ⟨m, hm, hnm, c, hrotK⟩ := hrot
    obtain ⟨w₁, w₂, g, hWi, hcov, hdisj⟩ := rot_tiling K hKc hKcv hS m hm c hrotK
    set W := K ∩ halfPlane c w₁ ∩ halfPlane c w₂
    have hWc : IsCompact W :=
      (hKc.inter_right (isClosed_halfPlane c w₁)).inter_right (isClosed_halfPlane c w₂)
    have hWcv : Convex ℝ W :=
      (hKcv.inter (convex_halfPlane c w₁)).inter (convex_halfPlane c w₂)
    have hWp : perimeter W ≠ ⊤ := by
      refine perimeter_inter_halfPlane_ne_top _ (hKc.isBounded.subset Set.inter_subset_left) ?_ c w₂
      exact perimeter_inter_halfPlane_ne_top K hKc.isBounded hKp c w₁
    rcases hnm with rfl | rfl
    · exact fair_from_tiling W hWc hWcv g hcov hdisj
    · exact fair_two_from_tiling W hWc hWcv hWi hWp g hcov hdisj
  · obtain ⟨m, hm, rfl, c, u, hu, hrefl, hrotK⟩ := hdih
    obtain ⟨w₁, w₂, g, hWi, hcov, hdisj⟩ := dihedral_tiling K hKc hKcv hS m hm c u hu hrefl hrotK
    set W := K ∩ halfPlane c w₁ ∩ halfPlane c w₂
    have hWc : IsCompact W :=
      (hKc.inter_right (isClosed_halfPlane c w₁)).inter_right (isClosed_halfPlane c w₂)
    have hWcv : Convex ℝ W :=
      (hKcv.inter (convex_halfPlane c w₁)).inter (convex_halfPlane c w₂)
    have hWp : perimeter W ≠ ⊤ := by
      refine perimeter_inter_halfPlane_ne_top _ (hKc.isBounded.subset Set.inter_subset_left) ?_ c w₂
      exact perimeter_inter_halfPlane_ne_top K hKc.isBounded hKp c w₁
    obtain ⟨Q, hQ⟩ := fair_two_from_tiling W hWc hWcv hWi hWp g hcov hdisj
    have h4m : 4 * m = 2 * (2 * m) := by ring
    let e : Fin (4 * m) ≃ Fin (2 * (2 * m)) := finCongr h4m
    refine ⟨fun i => Q (e i), fun i => hQ.1 (e i), ?_, ?_,
      fun i j => hQ.2.2.2.1 (e i) (e j), fun i j => hQ.2.2.2.2 (e i) (e j)⟩
    · intro i j hij
      exact hQ.2.1 (e i) (e j) (fun h => hij (e.injective h))
    · rw [← hQ.2.2.1]
      ext x
      simp only [Set.mem_iUnion]
      exact ⟨fun ⟨i, hi⟩ => ⟨e i, hi⟩, fun ⟨j, hj⟩ => ⟨e.symm j, by simpa using hj⟩⟩


end CFP

theorem OMA.solution : OMA.R_opg_textbf_convex_fair_partitions_of_convex_polygons_R1.H1 := CFP.main
