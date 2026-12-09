import OMAStatements.S_mo_164337
import Mathlib

namespace OMA.S_mo_164337

open Set Finset
open scoped BigOperators Classical

variable {n p : ℕ}

abbrev Mat (n p : ℕ) := Matrix (Fin n) (Fin p) ℝ

def colForm (D : Mat n p) (j : Fin p) : Vec n →ₗ[ℝ] ℝ :=
  (LinearMap.proj j).comp D.transpose.mulVecLin

lemma colForm_apply (D : Mat n p) (j : Fin p) (x : Vec n) :
    colForm D j x = ∑ i : Fin n, D i j * x i := rfl

lemma colForm_mulVec (D : Mat n p) (j : Fin p) (x : Vec n) :
    colForm D j x = D.transpose.mulVec x j := rfl

lemma colForm_basis (D : Mat n p) (j : Fin p) (i : Fin n) :
    colForm D j (Pi.single i 1) = D i j := by
  simp [colForm_apply, Pi.single_apply, mul_ite]

lemma colForm_continuous (D : Mat n p) (j : Fin p) : Continuous (colForm D j) :=
  (colForm D j).continuous_of_finiteDimensional

lemma l1_eq (D : Mat n p) (x : Vec n) :
    l1Value D x = ∑ j : Fin p, |colForm D j x| := rfl

lemma l1_nonneg (D : Mat n p) (x : Vec n) : 0 ≤ l1Value D x :=
  Finset.sum_nonneg fun _ _ => abs_nonneg _

lemma continuous_l1 (D : Mat n p) : Continuous (l1Value D) :=
  continuous_finsetSum _ fun j _ => (colForm_continuous D j).abs

lemma l1_zero (D : Mat n p) : l1Value D 0 = 0 := by simp [l1_eq]

lemma l1_smul (D : Mat n p) (t : ℝ) (x : Vec n) :
    l1Value D (t • x) = |t| * l1Value D x := by
  simp [l1_eq, abs_mul, Finset.mul_sum]

lemma finrank_vec (n : ℕ) : Module.finrank ℝ (Vec n) = n := by simp [Vec]

lemma exists_pivot (D : Mat n p) (hn : 0 < n) (hD : D.rank = n) :
    ∃ j, colForm D j ≠ 0 := by
  by_contra! h
  have hzero : D = 0 := by
    ext i j
    simpa [colForm_basis] using LinearMap.congr_fun (h j) (Pi.single i 1)
  simp [hzero] at hD
  omega

-- Strict sign patterns use a fixed false bit on zero columns.
def signWeight (b : Bool) : ℝ := if b then 1 else -1

lemma signWeight_cases (b : Bool) : signWeight b = 1 ∨ signWeight b = -1 := by
  cases b <;> simp [signWeight]

lemma signWeight_le_abs (b : Bool) (t : ℝ) : signWeight b * t ≤ |t| := by
  rcases signWeight_cases b with h | h
  · simpa [h] using le_abs_self t
  · simpa [h] using neg_le_abs t

lemma signWeight_eq_abs {b : Bool} {t : ℝ} (h : 0 ≤ signWeight b * t) :
    signWeight b * t = |t| := by
  rcases signWeight_cases b with hb | hb
  · rw [hb, one_mul] at h ⊢
    exact (abs_of_nonneg h).symm
  · rw [hb, neg_one_mul] at h ⊢
    exact (abs_of_nonpos (neg_nonneg.mp h)).symm

def signForm (D : Mat n p) (b : Fin p → Bool) : Vec n →ₗ[ℝ] ℝ :=
  ∑ j : Fin p, signWeight (b j) • colForm D j

lemma signForm_apply (D : Mat n p) (b : Fin p → Bool) (x : Vec n) :
    signForm D b x = ∑ j : Fin p, signWeight (b j) * colForm D j x := by
  simp [signForm, LinearMap.sum_apply]

lemma signForm_le (D : Mat n p) (b : Fin p → Bool) (x : Vec n) :
    signForm D b x ≤ l1Value D x := by
  rw [signForm_apply, l1_eq]
  exact Finset.sum_le_sum fun j _ => signWeight_le_abs _ _

lemma abs_signForm_le (D : Mat n p) (b : Fin p → Bool) (x : Vec n) :
    |signForm D b x| ≤ l1Value D x := by
  rw [signForm_apply, l1_eq]
  calc
    |∑ j : Fin p, signWeight (b j) * colForm D j x| ≤
        ∑ j : Fin p, |signWeight (b j) * colForm D j x| := Finset.abs_sum_le_sum_abs _ _
    _ = _ := Finset.sum_congr rfl fun j _ => by
      rcases signWeight_cases (b j) with h | h <;> simp [h]

lemma signForm_eq_l1 (D : Mat n p) (b : Fin p → Bool) (x : Vec n)
    (h : ∀ j, 0 ≤ signWeight (b j) * colForm D j x) : signForm D b x = l1Value D x := by
  rw [signForm_apply, l1_eq]
  exact Finset.sum_congr rfl fun j _ => signWeight_eq_abs (h j)

def Realizes (D : Mat n p) (b : Fin p → Bool) (x : Vec n) : Prop :=
  ∀ j, if colForm D j = 0 then b j = false else 0 < signWeight (b j) * colForm D j x

lemma realizes_zero {D : Mat n p} {b : Fin p → Bool} {x : Vec n}
    (h : Realizes D b x) {j : Fin p} (hj : colForm D j = 0) : b j = false := by
  simpa [hj] using h j

lemma realizes_pos {D : Mat n p} {b : Fin p → Bool} {x : Vec n}
    (h : Realizes D b x) {j : Fin p} (hj : colForm D j ≠ 0) :
    0 < signWeight (b j) * colForm D j x := by
  simpa [hj] using h j

lemma realizes_eq {D : Mat n p} {b : Fin p → Bool} {x : Vec n}
    (h : Realizes D b x) : signForm D b x = l1Value D x := by
  apply signForm_eq_l1
  intro j
  by_cases hj : colForm D j = 0
  · simp [hj]
  · exact (realizes_pos h hj).le

lemma realizes_smul {D : Mat n p} {b : Fin p → Bool} {x : Vec n}
    (h : Realizes D b x) {t : ℝ} (ht : 0 < t) : Realizes D b (t • x) := by
  intro j
  by_cases hj : colForm D j = 0
  · simp [hj, realizes_zero h hj]
  · simp only [hj, if_false, map_smul, smul_eq_mul, mul_left_comm (signWeight (b j))]
    exact mul_pos ht (realizes_pos h hj)

lemma strict_at_witness {D : Mat n p} {b c : Fin p → Bool} {x y : Vec n}
    (hb : Realizes D b x) (hc : Realizes D c y) (hne : b ≠ c) :
    signForm D c x < l1Value D x := by
  classical
  obtain ⟨j, hj⟩ : ∃ j, b j ≠ c j := by
    by_contra! h
    exact hne (funext h)
  have hz : colForm D j ≠ 0 := by
    intro h
    exact hj ((realizes_zero hb h).trans (realizes_zero hc h).symm)
  have hp := realizes_pos hb hz
  have hweights : signWeight (c j) = -signWeight (b j) := by
    cases h₁ : b j <;> cases h₂ : c j <;> simp_all [signWeight]
  rw [signForm_apply, l1_eq]
  refine Finset.sum_lt_sum (fun i _ => signWeight_le_abs _ _) ⟨j, mem_univ _, ?_⟩
  rw [hweights, neg_mul]
  exact (neg_neg_of_pos hp).trans_le (abs_nonneg _)

lemma isOpen_realizes (D : Mat n p) (b : Fin p → Bool) :
    IsOpen {x | Realizes D b x} := by
  classical
  rw [show {x | Realizes D b x} = ⋂ j : Fin p, {x | if colForm D j = 0 then b j = false
    else 0 < signWeight (b j) * colForm D j x} by ext x; simp [Realizes]]
  apply isOpen_iInter_of_finite
  intro j
  by_cases hj : colForm D j = 0
  · simp only [hj, if_true]
    by_cases hb : b j = false <;> simp [hb]
  · simp only [hj, if_false]
    exact isOpen_lt continuous_const (continuous_const.mul (colForm_continuous D j))

lemma dense_regular (D : Mat n p) :
    Dense {x | ∀ j, colForm D j ≠ 0 → colForm D j x ≠ 0} := by
  classical
  let U (j : Fin p) : Set (Vec n) := if colForm D j = 0 then univ
    else (LinearMap.ker (colForm D j) : Set (Vec n))ᶜ
  have hU : {x | ∀ j, colForm D j ≠ 0 → colForm D j x ≠ 0} = ⋂ j, U j := by
    ext x
    simp only [mem_ofPred_eq, mem_iInter]
    apply forall_congr'
    intro j
    by_cases h : colForm D j = 0 <;> simp [U, h]
  rw [hU]
  apply dense_iInter_of_isOpen
  · intro j
    by_cases h : colForm D j = 0
    · simp [U, h]
    · simp only [U, if_neg h, isOpen_compl_iff]
      exact isClosed_eq (colForm_continuous D j) continuous_const
  · intro j
    by_cases h : colForm D j = 0
    · simp [U, h]
    · simp only [U, if_neg h, ← interior_eq_empty_iff_dense_compl]
      by_contra hInt
      apply h
      apply LinearMap.ker_eq_top.mp
      exact Submodule.eq_top_of_nonempty_interior' _ (Set.nonempty_iff_ne_empty.mpr hInt)

abbrev Pattern (D : Mat n p) := {b : Fin p → Bool // ∃ x, Realizes D b x}

-- Avoiding the nonzero column kernels while preserving existing strict signs
-- gives a realized supporting form at every point.
lemma active_pattern (D : Mat n p) (x : Vec n) :
    ∃ b : Pattern D, signForm D b.val x = l1Value D x := by
  classical
  let A (j : Fin p) : Set (Vec n) :=
    if 0 < colForm D j x then {y | 0 < colForm D j y}
    else if colForm D j x < 0 then {y | colForm D j y < 0} else univ
  have hAo (j) : IsOpen (A j) := by
    unfold A
    split_ifs
    · exact isOpen_lt continuous_const (colForm_continuous D j)
    · exact isOpen_lt (colForm_continuous D j) continuous_const
    · exact isOpen_univ
  have hAx (j) : x ∈ A j := by unfold A; split_ifs <;> first | assumption | exact mem_univ _
  obtain ⟨y, hyA, hy⟩ := (dense_regular D).inter_open_nonempty (⋂ j, A j)
    (isOpen_iInter_of_finite hAo) ⟨x, mem_iInter.mpr hAx⟩
  let b : Fin p → Bool := fun j => decide (0 < colForm D j y)
  have hb : Realizes D b y := by
    intro j
    by_cases h : colForm D j = 0
    · simp [h, b]
    · rw [if_neg h]
      rcases lt_or_gt_of_ne (hy j h) with hh | hh
      · simp [b, signWeight, hh, not_lt_of_gt hh]
      · simp [b, signWeight, hh]
  refine ⟨⟨b, y, hb⟩, signForm_eq_l1 D b x fun j => ?_⟩
  have hj := mem_iInter.mp hyA j
  unfold A at hj
  split_ifs at hj with hpos hneg
  · change 0 < colForm D j y at hj
    simp [b, signWeight, hj, hpos.le]
  · change colForm D j y < 0 at hj
    simp [b, signWeight, not_lt_of_gt hj, hneg.le]
  · have hz : colForm D j x = 0 := le_antisymm (le_of_not_gt hpos) (le_of_not_gt hneg)
    simp [hz]


lemma exists_pos_along {U : Set (Vec n)} (hU : IsOpen U) {z : Vec n} (hz : z ∈ U)
    (v : Vec n) : ∃ t : ℝ, 0 < t ∧ z + t • v ∈ U := by
  let f (t : ℝ) : Vec n := z + t • v
  have ho : IsOpen (f ⁻¹' U) := hU.preimage
    (continuous_const.add (continuous_id.smul continuous_const))
  have h0 : (0 : ℝ) ∈ f ⁻¹' U := by simpa [f] using hz
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp ho 0 h0
  refine ⟨ε / 2, by positivity, hball ?_⟩
  rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos (by positivity)]
  linarith

lemma linear_zero_of_local_max {f : Vec n →ₗ[ℝ] ℝ} {U : Set (Vec n)}
    (hU : IsOpen U) {z : Vec n} (hz : z ∈ U)
    (hle : ∀ x ∈ U, f x ≤ f z) : f = 0 := by
  have hglobal (v : Vec n) : f v ≤ 0 := by
    obtain ⟨t, ht, hmem⟩ := exists_pos_along hU hz v
    have h := hle _ hmem
    simp only [map_add, map_smul, smul_eq_mul, add_le_iff_nonpos_right] at h
    exact nonpos_of_mul_nonpos_right h ht
  apply LinearMap.ext
  intro v
  change f v = 0
  exact le_antisymm (hglobal v) (by simpa using hglobal (-v))

lemma linear_eq_of_local_le {f g : Vec n →ₗ[ℝ] ℝ} {U : Set (Vec n)}
    (hU : IsOpen U) {z : Vec n} (hz : z ∈ U) (heq : f z = g z)
    (hle : ∀ x ∈ U, f x ≤ g x) : f = g := by
  apply sub_eq_zero.mp
  refine linear_zero_of_local_max hU hz fun x hx => ?_
  simpa [LinearMap.sub_apply, heq] using hle x hx

lemma mem_levelSpace (f : Vec n →ₗ[ℝ] ℝ) (z x : Vec n) :
    x ∈ AffineSubspace.mk' z f.ker ↔ f x = f z := by
  rw [AffineSubspace.mem_mk', vsub_eq_sub, LinearMap.mem_ker, map_sub, sub_eq_zero]

lemma finrank_ker_add_one {f : Vec n →ₗ[ℝ] ℝ} {z : Vec n} (hz : f z = 1) :
    Module.finrank ℝ f.ker + 1 = n := by
  have hr : f.range = ⊤ := LinearMap.range_eq_top.mpr fun a =>
    ⟨a • z, by simp [hz]⟩
  have h := f.finrank_range_add_finrank_ker
  rw [hr, finrank_vec] at h
  simpa [Nat.add_comm] using h

def patternFace (D : Mat n p) (b : Pattern D) : Set (Vec n) :=
  {x ∈ unitPolytope D | signForm D b.val x = 1}

lemma pattern_witness (D : Mat n p) (j : Fin p) (hj : colForm D j ≠ 0) (b : Pattern D) :
    ∃ z, Realizes D b.val z ∧ l1Value D z = 1 := by
  obtain ⟨x, hx⟩ := b.property
  have hxpos : 0 < l1Value D x := by
    have h := realizes_pos hx hj
    have h₁ : 0 < |colForm D j x| := h.trans_le (signWeight_le_abs _ _)
    rw [l1_eq]
    exact h₁.trans_le (Finset.single_le_sum (fun i _ => abs_nonneg (colForm D i x)) (mem_univ j))
  refine ⟨(l1Value D x)⁻¹ • x, realizes_smul hx (inv_pos.mpr hxpos), ?_⟩
  rw [l1_smul, abs_of_pos (inv_pos.mpr hxpos), inv_mul_cancel₀ hxpos.ne']

-- A strict witness gives an open patch of the level hyperplane.
lemma patternFace_mem (D : Mat n p) (j : Fin p) (hj : colForm D j ≠ 0) (b : Pattern D) :
    patternFace D b ∈ facets D := by
  obtain ⟨z, hz, hnorm⟩ := pattern_witness D j hj b
  let f := signForm D b.val
  have hfz : f z = 1 := (realizes_eq hz).trans hnorm
  have hzF : z ∈ patternFace D b := ⟨hnorm.le, hfz⟩
  refine ⟨⟨z, hzF⟩, fun _ => ⟨f.toContinuousLinearMap, ?_⟩, ?_⟩
  · ext x
    change (x ∈ unitPolytope D ∧ f x = 1) ↔ _
    constructor
    · rintro ⟨hx, hx'⟩
      exact ⟨hx, fun y (hy : l1Value D y ≤ 1) => (signForm_le D b.val y).trans (hy.trans_eq hx'.symm)⟩
    · rintro ⟨hx, hmax⟩
      exact ⟨hx, le_antisymm ((signForm_le D b.val x).trans hx) (hfz ▸ hmax z hzF.1)⟩
  · have hspan : affineSpan ℝ (patternFace D b) ≤ AffineSubspace.mk' z f.ker :=
      affineSpan_le.mpr fun x hx => (mem_levelSpace f z x).mpr (hx.2.trans hfz.symm)
    have hdir : (affineSpan ℝ (patternFace D b)).direction = f.ker := by
      apply le_antisymm
      · simpa only [AffineSubspace.direction_mk'] using AffineSubspace.direction_le hspan
      · intro v hv
        obtain ⟨t, ht, hm⟩ := exists_pos_along (isOpen_realizes D b.val) hz v
        have hv0 := LinearMap.mem_ker.mp hv
        have hf : f (z + t • v) = 1 := by simp [hfz, hv0]
        have hmem : z + t • v ∈ patternFace D b := ⟨(realizes_eq hm).symm.trans_le hf.le, hf⟩
        have htv := AffineSubspace.vsub_mem_direction (subset_affineSpan ℝ _ hmem)
          (subset_affineSpan ℝ _ hzF)
        rw [vsub_eq_sub, add_sub_cancel_left] at htv
        exact (Submodule.smul_mem_iff _ ht.ne').mp htv
    rw [hdir]
    exact finrank_ker_add_one hfz

lemma patternFace_injective (D : Mat n p) (j : Fin p) (hj : colForm D j ≠ 0) :
    Function.Injective (patternFace D) := by
  intro b c heq
  obtain ⟨z, hz, hnorm⟩ := pattern_witness D j hj b
  obtain ⟨w, hw⟩ := c.property
  apply Subtype.ext
  by_contra hne
  have hzF : z ∈ patternFace D b := ⟨hnorm.le, (realizes_eq hz).trans hnorm⟩
  rw [heq] at hzF
  have h := strict_at_witness hz hw hne
  rw [hzF.2, hnorm] at h
  exact (lt_irrefl _) h

lemma pattern_intersection (D : Mat n p) :
    unitPolytope D = ⋂ b : Pattern D, {x | signForm D b.val x ≤ 1} := by
  ext x
  simp only [unitPolytope, Set.mem_ofPred_eq, mem_iInter]
  constructor
  · exact fun h b => (signForm_le D b.val x).trans h
  · intro h
    obtain ⟨b, hb⟩ := active_pattern D x
    exact hb ▸ h b

lemma convex_unitPolytope (D : Mat n p) : Convex ℝ (unitPolytope D) := by
  rw [pattern_intersection]
  refine convex_iInter fun b => ?_
  exact convex_halfSpace_le (signForm D b.val).isLinear 1

lemma affineSpan_unitPolytope (D : Mat n p) : affineSpan ℝ (unitPolytope D) = ⊤ := by
  have hopen : IsOpen {x | l1Value D x < 1} := isOpen_lt (continuous_l1 D) continuous_const
  have hzero : (0 : Vec n) ∈ {x | l1Value D x < 1} := by simp [l1_zero]
  have hsub : {x | l1Value D x < 1} ⊆ unitPolytope D := fun _ (hx : l1Value D _ < 1) => show l1Value D _ ≤ 1 from le_of_lt hx
  exact top_unique ((hopen.affineSpan_eq_top ⟨0, hzero⟩) ▸ affineSpan_mono ℝ hsub)

lemma exposed_eq_inter_span {P F : Set (Vec n)} (hF : IsExposed ℝ P F) (hne : F.Nonempty) :
    F = P ∩ (affineSpan ℝ F : Set (Vec n)) := by
  obtain ⟨z, hz⟩ := hne
  obtain ⟨l, hdef⟩ := hF ⟨z, hz⟩
  have hz' : z ∈ {x ∈ P | ∀ y ∈ P, l y ≤ l x} := hdef ▸ hz
  have hsub : affineSpan ℝ F ≤ AffineSubspace.mk' z l.toLinearMap.ker := by
    apply affineSpan_le.mpr
    intro x hx
    have hx' := hdef ▸ hx
    exact (mem_levelSpace l.toLinearMap z x).mpr (le_antisymm (hz'.2 x hx'.1) (hx'.2 z hz'.1))
  refine subset_antisymm (fun x hx => ⟨hF.subset hx, subset_affineSpan ℝ F hx⟩) ?_
  rintro x ⟨hxP, hxS⟩
  rw [hdef]
  have hxEq := (mem_levelSpace l.toLinearMap z x).mp (hsub hxS)
  exact ⟨hxP, fun y hy => (hz'.2 y hy).trans_eq hxEq.symm⟩

lemma facet_norm_eq (D : Mat n p) {F : Set (Vec n)} (hF : F ∈ facets D) {x : Vec n}
    (hx : x ∈ F) : l1Value D x = 1 := by
  obtain ⟨_, hExp, hdim⟩ := hF
  obtain ⟨l, Fdef⟩ := hExp ⟨x, hx⟩
  have hx' : x ∈ {z ∈ unitPolytope D | ∀ y ∈ unitPolytope D, l y ≤ l z} := Fdef ▸ hx
  apply le_antisymm hx'.1
  by_contra! hlt
  have hzero : l.toLinearMap = 0 := by
    apply linear_zero_of_local_max (isOpen_lt (continuous_l1 D) continuous_const :
      IsOpen {z | l1Value D z < 1}) (z := x) hlt
    intro z hz
    simpa using hx'.2 z (show l1Value D z ≤ 1 from le_of_lt hz)
  have hl : l = 0 := ContinuousLinearMap.ext fun v => LinearMap.congr_fun hzero v
  have heq : F = unitPolytope D := by simpa [hl] using Fdef
  rw [heq, affineSpan_unitPolytope, AffineSubspace.direction_top] at hdim
  simp at hdim

lemma strict_point_of_finite {ι : Type*} {F : Set (Vec n)} (hF : Convex ℝ F)
    (hN : F.Nonempty) (a : ι → Vec n →ₗ[ℝ] ℝ) (s : Finset ι)
    (hle : ∀ i, ∀ x ∈ F, a i x ≤ 1) (hlt : ∀ i ∈ s, ∃ x ∈ F, a i x < 1) :
    ∃ x ∈ F, ∀ i ∈ s, a i x < 1 := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    obtain ⟨z, hz⟩ := hN
    exact ⟨z, hz, by simp⟩
  | @insert i s hi ih =>
    obtain ⟨x, hx, hxs⟩ := ih fun j hj => hlt j (mem_insert_of_mem hj)
    obtain ⟨y, hy, hyi⟩ := hlt i (mem_insert_self _ _)
    refine ⟨(1 / 2 : ℝ) • x + (1 / 2 : ℝ) • y, hF hx hy (by norm_num) (by norm_num)
      (by norm_num), ?_⟩
    intro j hj
    simp only [map_add, map_smul, smul_eq_mul]
    rcases mem_insert.mp hj with rfl | hj
    · linarith [hle j x hx]
    · linarith [hxs j hj, hle j y hy]

-- A finite family of supporting forms covers the boundary. Convexity forces
-- one form to be tight on the whole facet.
lemma all_facets_are_patterns (D : Mat n p) (j : Fin p) (hj : colForm D j ≠ 0)
    {F : Set (Vec n)} (hF : F ∈ facets D) : ∃ b : Pattern D, patternFace D b = F := by
  classical
  let : Fintype (Pattern D) := Fintype.ofFinite _
  have hboundary := fun x hx => facet_norm_eq D hF (x := x) hx
  obtain ⟨hn, hExp, hdim⟩ := hF
  have hcovered : ∃ b : Pattern D, F ⊆ patternFace D b := by
    by_contra! h
    have hlt : ∀ b : Pattern D, ∃ x ∈ F, signForm D b.val x < 1 := by
      intro b
      obtain ⟨x, hx, hxb⟩ := Set.not_subset.mp (h b)
      have hxP := hExp.subset hx
      exact ⟨x, hx, lt_of_le_of_ne ((signForm_le D b.val x).trans hxP) fun heq => hxb ⟨hxP, heq⟩⟩
    obtain ⟨x, hx, hs⟩ := strict_point_of_finite (hExp.convex (convex_unitPolytope D)) hn
      (fun b : Pattern D => signForm D b.val) univ
      (fun b y hy => (signForm_le D b.val y).trans (hExp.subset hy)) fun b _ => hlt b
    obtain ⟨b, hb⟩ := active_pattern D x
    rw [hboundary x hx] at hb
    exact (ne_of_lt (hs b (mem_univ b))) hb
  obtain ⟨b, hsub⟩ := hcovered
  obtain ⟨hbn, hbExp, hbdim⟩ := patternFace_mem D j hj b
  have hs : affineSpan ℝ F ≤ affineSpan ℝ (patternFace D b) := affineSpan_mono ℝ hsub
  have heq : affineSpan ℝ F = affineSpan ℝ (patternFace D b) := by
    refine AffineSubspace.eq_of_direction_eq_of_nonempty_of_le ?_ ?_ hs
    · exact Submodule.eq_of_le_of_finrank_le (AffineSubspace.direction_le hs) (by omega)
    · exact hn.mono (subset_affineSpan ℝ F)
  rw [exposed_eq_inter_span hExp hn, heq, ← exposed_eq_inter_span hbExp hbn]
  exact ⟨b, rfl⟩

noncomputable def patternEquivFacets (D : Mat n p) (j : Fin p) (hj : colForm D j ≠ 0) :
    Pattern D ≃ ↥(facets D) :=
  Equiv.ofBijective (fun b => ⟨patternFace D b, patternFace_mem D j hj b⟩)
    ⟨fun _ _ h => patternFace_injective D j hj (congrArg Subtype.val h),
      fun F => (all_facets_are_patterns D j hj F.property).imp fun _ h => Subtype.ext h⟩

-- Fix the sign at a nonzero column to choose one pattern from each opposite pair.
abbrev PositivePattern (D : Mat n p) (j : Fin p) := {b : Pattern D // b.val j = true}

noncomputable def flipBits (D : Mat n p) (b : Fin p → Bool) : Fin p → Bool :=
  fun j => if colForm D j = 0 then false else !b j

lemma signWeight_not (b : Bool) : signWeight (!b) = -signWeight b := by
  cases b <;> norm_num [signWeight]

lemma realizes_flip {D : Mat n p} {b : Fin p → Bool} {x : Vec n} (h : Realizes D b x) :
    Realizes D (flipBits D b) (-x) := by
  intro j
  by_cases hj : colForm D j = 0
  · simp [hj, flipBits]
  · simpa [hj, flipBits, signWeight_not] using realizes_pos h hj

noncomputable def flipPattern (D : Mat n p) (b : Pattern D) : Pattern D :=
  ⟨flipBits D b.val, by obtain ⟨x, hx⟩ := b.property; exact ⟨-x, realizes_flip hx⟩⟩

lemma flipPattern_col (D : Mat n p) (b : Pattern D) {j : Fin p} (hj : colForm D j ≠ 0) :
    (flipPattern D b).val j = !b.val j := by simp [flipPattern, flipBits, hj]

lemma flipPattern_twice (D : Mat n p) (b : Pattern D) : flipPattern D (flipPattern D b) = b := by
  obtain ⟨x, hx⟩ := b.property
  apply Subtype.ext
  funext j
  by_cases h : colForm D j = 0
  · simp [flipPattern, flipBits, h, realizes_zero hx h]
  · simp [flipPattern, flipBits, h]

lemma signForm_flip (D : Mat n p) (b : Pattern D) (x : Vec n) :
    signForm D (flipPattern D b).val x = -signForm D b.val x := by
  simp only [signForm_apply, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases h : colForm D j = 0
  · simp [h]
  · simp [flipPattern_col D b h, signWeight_not]

noncomputable def pairPattern (D : Mat n p) (j : Fin p) :
    Bool × PositivePattern D j → Pattern D :=
  fun (s, b) => if s then b.val else flipPattern D b.val

lemma pairPattern_sign (D : Mat n p) (j : Fin p) (hj : colForm D j ≠ 0)
    (q : Bool × PositivePattern D j) : (pairPattern D j q).val j = q.1 := by
  obtain ⟨s, b⟩ := q
  cases s <;> simp [pairPattern, flipPattern_col D b.val hj, b.property]

noncomputable def patternPairs (D : Mat n p) (j : Fin p) (hj : colForm D j ≠ 0) :
    Bool × PositivePattern D j ≃ Pattern D := by
  apply Equiv.ofBijective (pairPattern D j)
  constructor
  · rintro ⟨s, b⟩ ⟨t, c⟩ h
    have hst : s = t := by
      simpa only [pairPattern_sign D j hj] using congrArg (fun q : Pattern D => q.val j) h
    subst t
    have hbc : b.val = c.val := by
      cases s
      · change flipPattern D b.val = flipPattern D c.val at h
        simpa only [flipPattern_twice] using congrArg (flipPattern D) h
      · simpa [pairPattern] using h
    exact Prod.ext rfl (Subtype.ext hbc)
  · intro b
    cases h : b.val j
    · have hn : (flipPattern D b).val j = true := by simp [flipPattern_col D b hj, h]
      exact ⟨(false, ⟨flipPattern D b, hn⟩), by simp [pairPattern, flipPattern_twice]⟩
    · exact ⟨(true, ⟨b, h⟩), rfl⟩

lemma card_facets (D : Mat n p) (j : Fin p) (hj : colForm D j ≠ 0) :
    (facets D).ncard = 2 * Nat.card (PositivePattern D j) := by
  rw [← Nat.card_coe_set_eq, ← Nat.card_congr (patternEquivFacets D j hj),
    ← Nat.card_congr (patternPairs D j hj), Nat.card_prod]
  simp [Nat.card_eq_fintype_card]

lemma facets_finite (D : Mat n p) (j : Fin p) (hj : colForm D j ≠ 0) : (facets D).Finite := by
  let : Finite ↥(facets D) := Finite.of_equiv _ (patternEquivFacets D j hj)
  exact Set.toFinite _

lemma active_positive_pattern (D : Mat n p) (j : Fin p) (hj : colForm D j ≠ 0) (x : Vec n) :
    ∃ b : PositivePattern D j, |signForm D b.val.val x| = l1Value D x := by
  obtain ⟨b, hb⟩ := active_pattern D x
  cases h : b.val j
  · have hn : (flipPattern D b).val j = true := by simp [flipPattern_col D b hj, h]
    exact ⟨⟨flipPattern D b, hn⟩, by rw [signForm_flip, abs_neg, hb, abs_of_nonneg (l1_nonneg D x)]⟩
  · exact ⟨⟨b, h⟩, by rw [hb, abs_of_nonneg (l1_nonneg D x)]⟩

lemma signForm_injective (D : Mat n p) : Function.Injective (fun b : Pattern D => signForm D b.val) := by
  intro b c heq
  apply Subtype.ext
  by_contra hne
  obtain ⟨x, hx⟩ := b.property
  obtain ⟨y, hy⟩ := c.property
  have h := strict_at_witness hx hy hne
  change signForm D b.val = signForm D c.val at heq
  rw [← heq, realizes_eq hx] at h
  exact (lt_irrefl _) h

-- A signed column active at a strict witness agrees with the facet form locally,
-- and the linear comparison then gives global equality.
lemma signed_column_at_pattern (D : Mat n p) (j : Fin p) (hj : colForm D j ≠ 0)
    {r : ℕ} (B : Mat n r) (hB : ∀ x : Vec n, l1Value D x = ‖B.transpose.mulVec x‖)
    (b : Pattern D) : ∃ q : Bool × Fin r,
      signWeight q.1 • colForm B q.2 = signForm D b.val := by
  obtain ⟨z, hz, hnorm⟩ := pattern_witness D j hj b
  have hN : ‖B.transpose.mulVec z‖ = 1 := (hB z).symm.trans hnorm
  have hact : ∃ k : Fin r, |colForm B k z| = 1 := by
    by_contra! h
    have hle := (pi_norm_le_iff_of_nonneg zero_le_one).mp hN.le
    have hlt : ‖B.transpose.mulVec z‖ < 1 := (pi_norm_lt_iff zero_lt_one).mpr fun k => by
      change ‖colForm B k z‖ < 1
      rw [Real.norm_eq_abs]
      exact lt_of_le_of_ne (by simpa only [Real.norm_eq_abs, colForm_mulVec] using hle k) (h k)
    exact hlt.ne hN
  obtain ⟨k, hk⟩ := hact
  let s := decide (0 ≤ colForm B k z)
  let g := signWeight s • colForm B k
  have hg : g z = 1 := by
    change signWeight s * colForm B k z = 1
    by_cases h : 0 ≤ colForm B k z
    · simpa [s, signWeight, h, abs_of_nonneg h] using hk
    · simpa [s, signWeight, h, abs_of_nonpos (le_of_not_ge h)] using hk
  refine ⟨(s, k), linear_eq_of_local_le (isOpen_realizes D b.val) hz
    (hg.trans ((realizes_eq hz).trans hnorm).symm) fun x hx => ?_⟩
  rw [realizes_eq hx, hB]
  exact (signWeight_le_abs s (colForm B k x)).trans
    (by simpa only [Real.norm_eq_abs, colForm_mulVec] using norm_le_pi_norm (B.transpose.mulVec x) k)

lemma facet_le_of_representation (D : Mat n p) (j : Fin p) (hj : colForm D j ≠ 0)
    {r : ℕ} (B : Mat n r) (hB : ∀ x : Vec n, l1Value D x = ‖B.transpose.mulVec x‖) :
    (facets D).ncard ≤ 2 * r := by
  classical
  choose f hf using signed_column_at_pattern D j hj B hB
  have hi : Function.Injective f := by
    intro b c h
    apply signForm_injective D
    change signForm D b.val = signForm D c.val
    rw [← hf b, ← hf c, h]
  have h := Nat.card_le_card_of_injective f hi
  rw [Nat.card_prod] at h
  rw [← Nat.card_coe_set_eq, ← Nat.card_congr (patternEquivFacets D j hj)]
  simpa [Nat.card_eq_fintype_card] using h

lemma representation_of_facet_le (D : Mat n p) (j : Fin p) (hj : colForm D j ≠ 0)
    {r : ℕ} (hr : (facets D).ncard ≤ 2 * r) :
    ∃ B : Mat n r, ∀ x : Vec n, l1Value D x = ‖B.transpose.mulVec x‖ := by
  classical
  rw [card_facets D j hj] at hr
  let : Fintype (PositivePattern D j) := Fintype.ofFinite _
  have hc : Fintype.card (PositivePattern D j) ≤ Fintype.card (Fin r) := by
    rw [← Nat.card_eq_fintype_card, Fintype.card_fin]
    omega
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le hc
  let a (b : PositivePattern D j) := signForm D b.val.val
  let g : Fin r → Vec n →ₗ[ℝ] ℝ := Function.extend e a fun _ => 0
  have hg (b) : g (e b) = a b := e.injective.extend_apply a _ b
  let B : Mat n r := Matrix.of fun i k => g k (Pi.single i 1)
  have hB (k : Fin r) : colForm B k = g k := by
    apply (Pi.basisFun ℝ (Fin n)).ext
    intro i
    simp [Pi.basisFun_apply, colForm_basis, B]
  refine ⟨B, fun x => le_antisymm ?_ ?_⟩
  · obtain ⟨b, hb⟩ := active_positive_pattern D j hj x
    have ht : ‖colForm B (e b) x‖ ≤ ‖B.transpose.mulVec x‖ := by
      rw [colForm_mulVec]
      exact norm_le_pi_norm (B.transpose.mulVec x) (e b)
    rwa [hB, hg, Real.norm_eq_abs, hb] at ht
  · apply (pi_norm_le_iff_of_nonneg (l1_nonneg D x)).mpr
    intro k
    change ‖colForm B k x‖ ≤ l1Value D x
    rw [hB, Real.norm_eq_abs]
    by_cases he : ∃ b, e b = k
    · obtain ⟨b, rfl⟩ := he
      rw [hg]
      exact abs_signForm_le D _ x
    · have h0 : g k = 0 := Function.extend_apply' a _ k he
      simpa [h0] using l1_nonneg D x


def subsetsBelow {ι : Type*} [DecidableEq ι] (s : Finset ι) (n : ℕ) : Finset (Finset ι) :=
  (range n).biUnion fun k => s.powersetCard k

lemma mem_subsetsBelow {ι : Type*} [DecidableEq ι] {s t : Finset ι} {n : ℕ} :
    t ∈ subsetsBelow s n ↔ t ⊆ s ∧ t.card < n := by
  rw [subsetsBelow, Finset.mem_biUnion]
  simp only [Finset.mem_range, Finset.mem_powersetCard]
  exact ⟨fun ⟨k, hk, hts, htk⟩ => ⟨hts, htk ▸ hk⟩, fun h => ⟨t.card, h.2, h.1, rfl⟩⟩

lemma card_subsetsBelow {ι : Type*} [DecidableEq ι] (s : Finset ι) (n : ℕ) :
    (subsetsBelow s n).card = ∑ k ∈ range n, s.card.choose k := by
  rw [subsetsBelow, card_biUnion (s.pairwise_disjoint_powersetCard.set_pairwise _)]
  simp

def positiveIndices (D : Mat n p) (j : Fin p) (b : PositivePattern D j) : Finset (Fin p) :=
  (univ.erase j).filter fun i => b.val.val i = true

lemma mem_positiveIndices (D : Mat n p) (j i : Fin p) (b : PositivePattern D j) :
    i ∈ positiveIndices D j b ↔ i ≠ j ∧ b.val.val i = true := by
  simp [positiveIndices]

lemma positiveIndices_inj (D : Mat n p) (j : Fin p) : Function.Injective (positiveIndices D j) := by
  intro b c h
  apply Subtype.ext
  apply Subtype.ext
  funext i
  by_cases hi : i = j
  · subst i
    exact b.property.trans c.property.symm
  · have hmem := Finset.ext_iff.mp h i
    simp only [mem_positiveIndices] at hmem
    cases hb : b.val.val i <;> cases hc : c.val.val i <;> simp_all

-- An n-element shattered set together with the pivot would give n + 1
-- linearly dependent forms. Orient the dependence at the pivot.
lemma exists_oriented_dependence (D : Mat n p) {j : Fin p} {s : Finset (Fin p)}
    (hj : j ∉ s) (hs : s.card = n) :
    ∃ c : Fin p → ℝ, 0 ≤ c j ∧ (∑ i ∈ insert j s, c i • colForm D i) = 0 ∧
      ∃ i ∈ insert j s, c i ≠ 0 := by
  classical
  have hd : ¬ LinearIndepOn ℝ (colForm D) (↑(insert j s) : Set (Fin p)) := by
    intro h
    have hi : LinearIndependent ℝ (fun i : (insert j s : Finset (Fin p)) => colForm D i.val) := h
    have hbound := hi.fintype_card_le_finrank
    change Fintype.card ↥(insert j s) ≤ Module.finrank ℝ (Module.Dual ℝ (Vec n)) at hbound
    rw [Fintype.card_coe, card_insert_of_notMem hj, hs, Subspace.dual_finrank_eq, finrank_vec] at hbound
    omega
  rw [linearIndepOn_finset_iff] at hd
  push Not at hd
  obtain ⟨c, hsum, i, hi, hc⟩ := hd
  rcases le_total 0 (c j) with h | h
  · exact ⟨c, h, hsum, i, hi, hc⟩
  · refine ⟨fun k => -c k, neg_nonneg.mpr h, ?_, i, hi, neg_ne_zero.mpr hc⟩
    calc
      _ = -(∑ k ∈ insert j s, c k • colForm D k) := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun k _ => ?_
        change (-c k) • colForm D k = -(c k • colForm D k)
        exact neg_smul (c k) (colForm D k)
      _ = 0 := by rw [hsum, neg_zero]

noncomputable def positiveFamily (D : Mat n p) (j : Fin p) : Finset (Finset (Fin p)) :=
  let : Fintype (PositivePattern D j) := Fintype.ofFinite _
  Finset.univ.image (positiveIndices D j)

lemma mem_positiveFamily (D : Mat n p) (j : Fin p) (s : Finset (Fin p)) :
    s ∈ positiveFamily D j ↔ ∃ b : PositivePattern D j, positiveIndices D j b = s := by
  classical
  simp [positiveFamily]

lemma no_shattering_at_dim (D : Mat n p) (j : Fin p) (hj : colForm D j ≠ 0)
    {s : Finset (Fin p)} (hs : s.card = n) :
    ¬ (positiveFamily D j).Shatters s := by
  classical
  intro hsh
  have hcols : s ⊆ univ.erase j ∧ ∀ i ∈ s, colForm D i ≠ 0 := by
    obtain ⟨u, hu, hsu⟩ := hsh.exists_superset
    obtain ⟨b, rfl⟩ := (mem_positiveFamily D j u).mp hu
    obtain ⟨x, hx⟩ := b.val.property
    refine ⟨hsu.trans (filter_subset _ _), fun i hi hzero => ?_⟩
    have htrue := (mem_positiveIndices D j i b).mp (hsu hi) |>.2
    rw [realizes_zero hx hzero] at htrue
    contradiction
  have hjs : j ∉ s := fun h => notMem_erase _ _ (hcols.1 h)
  obtain ⟨c, hcj, heq, k, hk, hck⟩ := exists_oriented_dependence D hjs hs
  let t := s.filter fun i => 0 < c i
  obtain ⟨u, hu, htrace⟩ := hsh (filter_subset (fun i => 0 < c i) s)
  obtain ⟨b, rfl⟩ := (mem_positiveFamily D j u).mp hu
  obtain ⟨x, hx⟩ := b.val.property
  have hterms (i) (hi : i ∈ insert j s) :
      0 ≤ c i * colForm D i x ∧ (c i ≠ 0 → 0 < c i * colForm D i x) := by
    rcases mem_insert.mp hi with he | hi
    · subst i
      have hxj : 0 < colForm D j x := by simpa [b.property, signWeight] using realizes_pos hx hj
      exact ⟨mul_nonneg hcj hxj.le, fun hne => mul_pos (lt_of_le_of_ne hcj hne.symm) hxj⟩
    · have hij := (mem_erase.mp (hcols.1 hi)).1
      have hlabel : b.val.val i = true ↔ 0 < c i := by
        simpa [t, hi, hij, mem_positiveIndices] using Finset.ext_iff.mp htrace i
      have hdir := realizes_pos hx (hcols.2 i hi)
      by_cases hc : 0 < c i
      · rw [hlabel.mpr hc] at hdir
        have hxi : 0 < colForm D i x := by simpa [signWeight] using hdir
        exact ⟨(mul_pos hc hxi).le, fun _ => mul_pos hc hxi⟩
      · have hfalse : b.val.val i = false := by
          cases hb : b.val.val i <;> simp_all
        rw [hfalse] at hdir
        have hxi : colForm D i x < 0 := by simpa [signWeight] using hdir
        have hci := le_of_not_gt hc
        exact ⟨mul_nonneg_of_nonpos_of_nonpos hci hxi.le,
          fun hne => mul_pos_of_neg_of_neg (lt_of_le_of_ne hci hne) hxi⟩
  have hpos := Finset.sum_pos' (fun i hi => (hterms i hi).1) ⟨k, hk, (hterms k hk).2 hck⟩
  have heval := LinearMap.congr_fun heq x
  simp only [LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul, LinearMap.zero_apply] at heval
  exact hpos.ne' heval

lemma positive_count_le (D : Mat n p) (j : Fin p) (hj : colForm D j ≠ 0) :
    Nat.card (PositivePattern D j) ≤ ∑ k ∈ range n, (p - 1).choose k := by
  classical
  let : Fintype (PositivePattern D j) := Fintype.ofFinite _
  have hsub : (positiveFamily D j).shatterer ⊆ subsetsBelow (univ.erase j) n := by
    intro s hs
    have hsh := mem_shatterer.mp hs
    apply mem_subsetsBelow.mpr
    refine ⟨?_, ?_⟩
    · obtain ⟨u, hu, hsu⟩ := hsh.exists_superset
      obtain ⟨b, rfl⟩ := (mem_positiveFamily D j u).mp hu
      exact hsu.trans (filter_subset _ _)
    · by_contra! hn
      obtain ⟨t, ht, htc⟩ := exists_subset_card_eq hn
      exact no_shattering_at_dim D j hj htc (hsh.mono_right ht)
  calc
    Nat.card (PositivePattern D j) = (positiveFamily D j).card := by
      rw [Nat.card_eq_fintype_card, ← card_univ, positiveFamily, card_image_of_injective _ (positiveIndices_inj D j)]
    _ ≤ (positiveFamily D j).shatterer.card := card_le_card_shatterer _
    _ ≤ (subsetsBelow (univ.erase j) n).card := card_le_card hsub
    _ = _ := by rw [card_subsetsBelow, card_erase_of_mem (mem_univ j), card_univ, Fintype.card_fin]


open Polynomial

-- A polynomial evaluated on moment-curve columns changes sign exactly at
-- the gaps containing one of the chosen midpoint roots.
def momentMatrix (n p : ℕ) : Mat n p :=
  Matrix.of fun i j => (j.val : ℝ) ^ i.val

lemma moment_rank (hp : n ≤ p) : (momentMatrix n p).rank = n := by
  have hsub : (momentMatrix n p).submatrix id (Fin.castLE hp) =
      (Matrix.vandermonde fun i : Fin n => (i.val : ℝ)).transpose := rfl
  have hinj : Function.Injective (fun i : Fin n => (i.val : ℝ)) := by
    intro i j h
    change (i.val : ℝ) = (j.val : ℝ) at h
    exact Fin.ext (by exact_mod_cast h)
  have hdet := Matrix.det_vandermonde_ne_zero_iff.mpr hinj
  have hr : ((Matrix.vandermonde fun i : Fin n => (i.val : ℝ)).transpose).rank = n := by
    rw [Matrix.rank_transpose, Matrix.rank_of_det_ne_zero hdet, Fintype.card_fin]
  refine le_antisymm (momentMatrix n p).rank_le_height ?_
  calc
    n = ((momentMatrix n p).submatrix id (Fin.castLE hp)).rank := by rw [hsub, hr]
    _ ≤ (momentMatrix n p).rank := Matrix.rank_submatrix_le _ _ _

lemma moment_col_ne (hn : 0 < n) (j : Fin p) : colForm (momentMatrix n p) j ≠ 0 := by
  intro h
  have hval := LinearMap.congr_fun h (Pi.single (⟨0, hn⟩ : Fin n) 1)
  simp [colForm_basis, momentMatrix] at hval

noncomputable def gapPolynomial (T : Finset (Fin (p - 1))) : ℝ[X] :=
  ∏ i ∈ T, (X - C ((i.val : ℝ) + 1 / 2))

lemma gapPolynomial_degree (T : Finset (Fin (p - 1))) : (gapPolynomial T).natDegree = T.card := by
  rw [gapPolynomial, Polynomial.natDegree_prod_of_monic (h := fun i _ => monic_X_sub_C _)]
  simp only [Polynomial.natDegree_X_sub_C]
  simp

lemma gapPolynomial_eval (T : Finset (Fin (p - 1))) (x : ℝ) :
    (gapPolynomial T).eval x = ∏ i ∈ T, (x - ((i.val : ℝ) + 1 / 2)) := by
  simp [gapPolynomial, eval_prod]

lemma gapPolynomial_eval_ne (T : Finset (Fin (p - 1))) (j : ℕ) :
    (gapPolynomial T).eval (j : ℝ) ≠ 0 := by
  rw [gapPolynomial_eval]
  refine Finset.prod_ne_zero_iff.mpr fun i _ => ?_
  rcases le_or_gt j i.val with h | h
  · have h' : (j : ℝ) ≤ (i.val : ℝ) := by exact_mod_cast h
    linarith
  · have h' : (i.val : ℝ) + 1 ≤ (j : ℝ) := by exact_mod_cast (Nat.succ_le_of_lt h)
    linarith

lemma moment_eval (P : ℝ[X]) (hP : P.natDegree < n) (j : Fin p) :
    colForm (momentMatrix n p) j (fun i => P.coeff i.val) = P.eval (j.val : ℝ) := by
  rw [colForm_apply, P.eval_eq_sum_range' hP, ← Fin.sum_univ_eq_sum_range]
  exact Finset.sum_congr rfl fun i _ => by simp [momentMatrix, mul_comm]

noncomputable def gapWitness (n : ℕ) (T : Finset (Fin (p - 1))) : Vec n :=
  (gapPolynomial T).eval 0 • fun i => (gapPolynomial T).coeff i.val

lemma gapWitness_eval (T : Finset (Fin (p - 1))) (hT : T.card < n) (j : Fin p) :
    colForm (momentMatrix n p) j (gapWitness n T) =
      (gapPolynomial T).eval 0 * (gapPolynomial T).eval (j.val : ℝ) := by
  rw [gapWitness, map_smul, smul_eq_mul, moment_eval]
  rwa [gapPolynomial_degree]

lemma gapWitness_regular (T : Finset (Fin (p - 1))) (hT : T.card < n) (j : Fin p) :
    colForm (momentMatrix n p) j (gapWitness n T) ≠ 0 := by
  rw [gapWitness_eval T hT j]
  exact mul_ne_zero (by simpa using gapPolynomial_eval_ne T 0) (gapPolynomial_eval_ne T j.val)

noncomputable def gapPattern (hn : 0 < n) (hp : 0 < p)
    (T : Finset (Fin (p - 1))) (hT : T.card < n) : PositivePattern (momentMatrix n p) ⟨0, hp⟩ := by
  let b : Fin p → Bool := fun j => decide (0 < colForm (momentMatrix n p) j (gapWitness n T))
  refine ⟨⟨b, gapWitness n T, ?_⟩, ?_⟩
  · intro j
    rw [if_neg (moment_col_ne hn j)]
    rcases lt_or_gt_of_ne (gapWitness_regular T hT j) with h | h
    · simp [b, signWeight, not_lt_of_gt h, h]
    · simp [b, signWeight, h]
  · have hz : colForm (momentMatrix n p) ⟨0, hp⟩ (gapWitness n T) =
        (gapPolynomial T).eval 0 * (gapPolynomial T).eval 0 := by
      simpa using gapWitness_eval T hT ⟨0, hp⟩
    have hp0 : (gapPolynomial T).eval 0 ≠ 0 := by simpa using gapPolynomial_eval_ne T 0
    simp only [b, hz, decide_eq_true_eq]
    exact mul_self_pos.mpr hp0

lemma gap_product_iff (T : Finset (Fin (p - 1))) (k : Fin (p - 1)) :
    (gapPolynomial T).eval (k.val : ℝ) * (gapPolynomial T).eval ((k.val : ℝ) + 1) < 0 ↔ k ∈ T := by
  classical
  rw [gapPolynomial_eval, gapPolynomial_eval, ← Finset.prod_mul_distrib]
  let f (i : Fin (p - 1)) : ℝ :=
    ((k.val : ℝ) - ((i.val : ℝ) + 1 / 2)) * ((k.val : ℝ) + 1 - ((i.val : ℝ) + 1 / 2))
  change (∏ i ∈ T, f i) < 0 ↔ k ∈ T
  have hf (i : Fin (p - 1)) (hi : i ≠ k) : 0 < f i := by
    have hv : i.val ≠ k.val := fun h => hi (Fin.ext h)
    rcases lt_or_gt_of_ne hv with hl | hl
    · have hle : (i.val : ℝ) + 1 ≤ (k.val : ℝ) := by exact_mod_cast (Nat.succ_le_of_lt hl)
      exact mul_pos (by linarith) (by linarith)
    · have hle : (k.val : ℝ) + 1 ≤ (i.val : ℝ) := by exact_mod_cast (Nat.succ_le_of_lt hl)
      exact mul_pos_of_neg_of_neg (by linarith) (by linarith)
  by_cases hk : k ∈ T
  · have hneg : f k < 0 := by dsimp [f]; nlinarith
    have hpos : 0 < ∏ i ∈ T.erase k, f i :=
      Finset.prod_pos fun i hi => hf i (mem_erase.mp hi).1
    rw [← Finset.mul_prod_erase T f hk]
    exact iff_of_true (mul_neg_of_neg_of_pos hneg hpos) hk
  · have hpos : 0 < ∏ i ∈ T, f i :=
      Finset.prod_pos fun i hi => hf i (fun e => hk (e ▸ hi))
    exact iff_of_false (not_lt_of_gt hpos) hk

lemma positive_labels_differ_iff {x y : ℝ} (hx : x ≠ 0) (hy : y ≠ 0) :
    (decide (0 < x) : Bool) ≠ decide (0 < y) ↔ x * y < 0 := by
  rw [mul_neg_iff]
  rcases lt_or_gt_of_ne hx with hx | hx <;> rcases lt_or_gt_of_ne hy with hy | hy <;>
    simp [hx, hy, not_lt_of_gt hx, not_lt_of_gt hy]

lemma gapPattern_detect (hn : 0 < n) (hp : 0 < p) (T : Finset (Fin (p - 1)))
    (hT : T.card < n) (k : Fin (p - 1)) :
    let i : Fin p := ⟨k.val, by have := k.isLt; omega⟩
    let j : Fin p := ⟨k.val + 1, by have := k.isLt; omega⟩
    (gapPattern hn hp T hT).val.val i ≠ (gapPattern hn hp T hT).val.val j ↔ k ∈ T := by
  dsimp only
  rw [show (gapPattern hn hp T hT).val.val =
      (fun j => decide (0 < colForm (momentMatrix n p) j (gapWitness n T))) from rfl]
  rw [positive_labels_differ_iff (gapWitness_regular T hT _) (gapWitness_regular T hT _),
    gapWitness_eval T hT, gapWitness_eval T hT]
  simp only [Nat.cast_add, Nat.cast_one]
  rw [mul_mul_mul_comm]
  have hpos : 0 < (gapPolynomial T).eval 0 * (gapPolynomial T).eval 0 :=
    mul_self_pos.mpr (by simpa using gapPolynomial_eval_ne T 0)
  rw [mul_neg_iff]
  simpa [not_lt_of_gt hpos, hpos] using gap_product_iff T k

lemma moment_count_lower (hn : 0 < n) (hp : 0 < p) :
    (∑ k ∈ range n, (p - 1).choose k) ≤ Nat.card (PositivePattern (momentMatrix n p) ⟨0, hp⟩) := by
  classical
  let A := subsetsBelow (univ : Finset (Fin (p - 1))) n
  let f (T : A) : PositivePattern (momentMatrix n p) ⟨0, hp⟩ :=
    gapPattern hn hp T.val ((mem_subsetsBelow.mp T.property).2)
  have hf : Function.Injective f := by
    intro T U h
    apply Subtype.ext
    ext k
    have ht := gapPattern_detect hn hp T.val ((mem_subsetsBelow.mp T.property).2) k
    have hu := gapPattern_detect hn hp U.val ((mem_subsetsBelow.mp U.property).2) k
    dsimp only at ht hu
    rw [← ht, ← hu]
    change (f T).val.val _ ≠ (f T).val.val _ ↔ (f U).val.val _ ≠ (f U).val.val _
    rw [h]
  have h := Nat.card_le_card_of_injective f hf
  rwa [Nat.card_eq_fintype_card, Fintype.card_coe, card_subsetsBelow, card_univ, Fintype.card_fin] at h

lemma facets_fin_zero (D : Mat 0 p) : facets D = ∅ := by
  ext F
  simp only [facets, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
  exact fun h => Nat.succ_ne_zero _ h.2.2

lemma l1_fin_zero (D : Mat 0 p) (x : Vec 0) : l1Value D x = 0 := by
  have hx : x = 0 := Subsingleton.elim _ _
  rw [hx]
  exact l1_zero D

lemma main_proof (n p : ℕ) (hp : n ≤ p) :
    (∀ D : Matrix (Fin n) (Fin p) ℝ, D.rank = n →
      (facets D).Finite ∧ (facets D).ncard ≤ facetBound n p ∧
      ∀ r : ℕ, (∃ B : Matrix (Fin n) (Fin r) ℝ,
        ∀ x : Vec n, l1Value D x = ‖B.transpose.mulVec x‖) ↔
          (facets D).ncard ≤ 2 * r) ∧
    (∃ D : Matrix (Fin n) (Fin p) ℝ,
      D.rank = n ∧ (facets D).ncard = facetBound n p) := by
  by_cases hn : 0 < n
  · have hposp := hn.trans_le hp
    constructor
    · intro D hD
      obtain ⟨j, hj⟩ := exists_pivot D hn hD
      refine ⟨facets_finite D j hj, ?_, fun r => ⟨?_, representation_of_facet_le D j hj⟩⟩
      · rw [card_facets D j hj, facetBound]
        exact Nat.mul_le_mul_left 2 (positive_count_le D j hj)
      · rintro ⟨B, hB⟩
        exact facet_le_of_representation D j hj B hB
    · refine ⟨momentMatrix n p, moment_rank hp, ?_⟩
      let j : Fin p := ⟨0, hposp⟩
      have hj := moment_col_ne hn j
      rw [card_facets _ j hj, facetBound]
      exact congrArg (2 * ·) (le_antisymm (positive_count_le _ j hj) (moment_count_lower hn hposp))
  · have h0 : n = 0 := by omega
    subst n
    constructor
    · intro D _
      rw [facets_fin_zero]
      refine ⟨Set.finite_empty, by simp [facetBound], fun r => ⟨by simp, fun _ => ⟨0, ?_⟩⟩⟩
      intro x
      simp [l1_fin_zero]
    · refine ⟨0, ?_, ?_⟩
      · simp
      · simp [facets_fin_zero, facetBound]

end OMA.S_mo_164337

theorem OMA.solution : type_of% @OMA.S_mo_164337.main := OMA.S_mo_164337.main_proof
