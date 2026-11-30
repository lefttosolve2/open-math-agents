import OMAStatements.S_mo_357981
import Mathlib

namespace OMA.P_mo_357981

open MeasureTheory Set Filter OMA.S_mo_357981
open scoped ENNReal NNReal Topology

private lemma measure_singleton_eq_zero_pt {n : ℕ}
    (μ : Measure (EuclideanSpace ℝ (Fin n)))
    (hinv : ∀ (Λ : EuclideanSpace ℝ (Fin n) ≃ᵢ EuclideanSpace ℝ (Fin n))
      (A : Set (EuclideanSpace ℝ (Fin n))), MeasurableSet A → μ (Λ '' A) = μ A)
    (x : EuclideanSpace ℝ (Fin n)) : μ {x} = μ {0} := by
  let Λ : EuclideanSpace ℝ (Fin n) ≃ᵢ EuclideanSpace ℝ (Fin n) :=
    ⟨Equiv.addRight x, isometry_add_right x⟩
  have himg : Λ '' ({0} : Set (EuclideanSpace ℝ (Fin n))) = {x} := by
    ext y
    simp only [mem_image, mem_singleton_iff, exists_eq_left]
    change 0 + x = y ↔ y = x
    rw [zero_add, eq_comm]
  rw [← himg]
  exact hinv Λ {0} (measurableSet_singleton 0)

private lemma hausdorffApprox_empty {n : ℕ} (φ : ℝ≥0 → ℝ≥0∞)
    (𝒞 : Set (Set (EuclideanSpace ℝ (Fin n)))) (δ : ℝ) :
    hausdorffApprox φ 𝒞 δ ∅ = 0 := by
  apply le_antisymm _ zero_le
  refine iInf_le_of_le ∅ ?_
  refine iInf_le_of_le countable_empty ?_
  refine iInf_le_of_le (empty_subset 𝒞) ?_
  refine iInf_le_of_le (fun _ h => False.elim h) ?_
  refine iInf_le_of_le (empty_subset _) ?_
  simp

private lemma hausdorffGauge_empty {n : ℕ} (φ : ℝ≥0 → ℝ≥0∞)
    (𝒞 : Set (Set (EuclideanSpace ℝ (Fin n)))) :
    hausdorffGauge φ 𝒞 ∅ = 0 := by
  simp [hausdorffGauge, hausdorffApprox_empty]

private lemma tsum_set_union_le {α : Type*} {s : ℕ → Set α} (f : α → ℝ≥0∞) :
    ∑' x : (⋃ m : ℕ, s m : Set α), f x.1 ≤ ∑' m : ℕ, ∑' x : s m, f x.1 := by
  classical
  have hchoice : ∀ x : (⋃ m : ℕ, s m : Set α), ∃ m : ℕ, x.1 ∈ s m :=
    fun x => mem_iUnion.mp x.2
  choose idx hidx using hchoice
  let g : (⋃ m : ℕ, s m : Set α) → Σ m : ℕ, s m := fun x => ⟨idx x, ⟨x.1, hidx x⟩⟩
  have hg_inj : Function.Injective g := by
    intro x y hxy
    have hval : x.1 = y.1 := congrArg (fun p : Σ m : ℕ, s m => p.2.1) hxy
    exact Subtype.ext hval
  calc
    ∑' x : (⋃ m : ℕ, s m : Set α), f x.1
        = ∑' x : (⋃ m : ℕ, s m : Set α), f (g x).2.1 := rfl
    _ ≤ ∑' p : (Σ m : ℕ, s m), f p.2.1 :=
        ENNReal.tsum_comp_le_tsum_of_injective hg_inj (fun p => f p.2.1)
    _ = ∑' m : ℕ, ∑' x : s m, f x.1 :=
        ENNReal.tsum_sigma' (fun p : (Σ m : ℕ, s m) => f p.2.1)

private lemma hausdorffApprox_iUnion_le {n : ℕ} (φ : ℝ≥0 → ℝ≥0∞)
    (𝒞 : Set (Set (EuclideanSpace ℝ (Fin n)))) (δ : ℝ)
    (A : ℕ → Set (EuclideanSpace ℝ (Fin n))) :
    hausdorffApprox φ 𝒞 δ (⋃ m, A m) ≤ ∑' m, hausdorffApprox φ 𝒞 δ (A m) := by
  by_cases htop : ∑' m, hausdorffApprox φ 𝒞 δ (A m) = ⊤
  · rw [htop]; exact le_top
  refine ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_
  have hfin : ∀ m, hausdorffApprox φ 𝒞 δ (A m) < ⊤ := fun m =>
    lt_of_le_of_lt (ENNReal.le_tsum m) (lt_top_iff_ne_top.mpr htop)
  have hex : ∀ m : ℕ, ∃ (s : Set (Set (EuclideanSpace ℝ (Fin n)))),
      s.Countable ∧ s ⊆ 𝒞 ∧ (∀ C ∈ s, Metric.ediam C < ENNReal.ofReal δ) ∧
      A m ⊆ ⋃ C ∈ s, C ∧
      ∑' C : s, φ (Metric.ediam C.1).toNNReal ≤
        hausdorffApprox φ 𝒞 δ (A m) + (ε : ℝ≥0∞) / 2 ^ (m + 1) := by
    intro m
    have hpos : (0 : ℝ≥0∞) < (ε : ℝ≥0∞) / 2 ^ (m + 1) :=
      ENNReal.div_pos (ENNReal.coe_pos.mpr hε).ne' (ENNReal.pow_ne_top (by norm_num))
    have hlt : hausdorffApprox φ 𝒞 δ (A m) <
        hausdorffApprox φ 𝒞 δ (A m) + (ε : ℝ≥0∞) / 2 ^ (m + 1) :=
      ENNReal.lt_add_right (hfin m).ne hpos.ne'
    simp only [hausdorffApprox, iInf_lt_iff] at hlt
    rcases hlt with ⟨s, hs_cnt, hs_sub, hs_diam, hs_cov, hs_le⟩
    exact ⟨s, hs_cnt, hs_sub, hs_diam, hs_cov, hs_le.le⟩
  choose s hs_cnt hs_sub hs_diam hs_cov hs_le using hex
  let U : Set (Set (EuclideanSpace ℝ (Fin n))) := ⋃ m, s m
  have hU_cnt : U.Countable := countable_iUnion hs_cnt
  have hU_sub : U ⊆ 𝒞 := iUnion_subset hs_sub
  have hU_diam : ∀ C ∈ U, Metric.ediam C < ENNReal.ofReal δ := by
    intro C hC
    rcases mem_iUnion.mp hC with ⟨m, hm⟩
    exact hs_diam m C hm
  have hU_cov : (⋃ m, A m) ⊆ ⋃ C ∈ U, C := by
    refine iUnion_subset fun m => (hs_cov m).trans ?_
    exact biUnion_subset_biUnion_left (subset_iUnion s m)
  refine iInf_le_of_le U ?_
  refine iInf_le_of_le hU_cnt ?_
  refine iInf_le_of_le hU_sub ?_
  refine iInf_le_of_le hU_diam ?_
  refine iInf_le_of_le hU_cov ?_
  calc
    ∑' C : U, φ (Metric.ediam C.1).toNNReal
        ≤ ∑' m, ∑' C : s m, φ (Metric.ediam C.1).toNNReal :=
          tsum_set_union_le (fun C => φ (Metric.ediam C).toNNReal)
    _ ≤ ∑' m, (hausdorffApprox φ 𝒞 δ (A m) + (ε : ℝ≥0∞) / 2 ^ (m + 1)) :=
        ENNReal.tsum_le_tsum hs_le
    _ = (∑' m, hausdorffApprox φ 𝒞 δ (A m)) + ∑' m : ℕ, (ε : ℝ≥0∞) / 2 ^ (m + 1) :=
        ENNReal.tsum_add
    _ = (∑' m, hausdorffApprox φ 𝒞 δ (A m)) + (ε : ℝ≥0∞) := by
        congr 1
        have hgeom : (∑' m : ℕ, ((2 : ℝ≥0∞)⁻¹) ^ (m + 1)) = 1 := by
          have h1 : ∀ m : ℕ, ((2 : ℝ≥0∞)⁻¹) ^ (m + 1) = (2 : ℝ≥0∞)⁻¹ * ((2 : ℝ≥0∞)⁻¹) ^ m :=
            fun m => by rw [pow_succ']
          simp_rw [h1, ENNReal.tsum_mul_left, ENNReal.tsum_geometric]
          have hsub : (1 : ℝ≥0∞) - 2⁻¹ = 2⁻¹ := by
            rw [ENNReal.sub_eq_of_eq_add (by norm_num)]
            exact ENNReal.inv_two_add_inv_two.symm
          rw [hsub, ENNReal.mul_inv_cancel (by norm_num) (by norm_num)]
        have hdiv : ∀ m : ℕ, (ε : ℝ≥0∞) / 2 ^ (m + 1) = (ε : ℝ≥0∞) * ((2 : ℝ≥0∞)⁻¹) ^ (m + 1) := by
          intro m
          rw [div_eq_mul_inv, ENNReal.inv_pow]
        simp_rw [hdiv, ENNReal.tsum_mul_left, hgeom, mul_one]

private lemma hausdorffGauge_iUnion_le {n : ℕ} (φ : ℝ≥0 → ℝ≥0∞)
    (𝒞 : Set (Set (EuclideanSpace ℝ (Fin n))))
    (A : ℕ → Set (EuclideanSpace ℝ (Fin n))) :
    hausdorffGauge φ 𝒞 (⋃ m, A m) ≤ ∑' m, hausdorffGauge φ 𝒞 (A m) := by
  refine iSup₂_le fun δ hδ => ?_
  calc
    hausdorffApprox φ 𝒞 δ (⋃ m, A m)
        ≤ ∑' m, hausdorffApprox φ 𝒞 δ (A m) := hausdorffApprox_iUnion_le φ 𝒞 δ A
    _ ≤ ∑' m, hausdorffGauge φ 𝒞 (A m) :=
        ENNReal.tsum_le_tsum fun m => le_iSup₂_of_le δ hδ le_rfl

private lemma exists_measurable_subset_measure_eq_pi :
    ∀ (n : ℕ) (μ : Measure (Fin n → ℝ)) [NullSingletonClass μ]
      (S : Set (Fin n → ℝ)), MeasurableSet S → μ S ≠ ⊤ →
      ∀ t : ℝ≥0∞, t ≤ μ S → ∃ T ⊆ S, MeasurableSet T ∧ μ T = t
  | 0, μ, _, S, _, _, t, ht => by
    have hS0 : μ S = 0 := (Set.subsingleton_of_subsingleton (s := S)).measure_zero μ
    rw [hS0] at ht
    have ht0 : t = 0 := le_antisymm ht zero_le
    exact ⟨∅, empty_subset S, MeasurableSet.empty, by simp [ht0]⟩
  | n + 1, μ, hno, S, hS, hfin, t, ht => by
    by_cases ht0 : t = 0
    · exact ⟨∅, empty_subset S, MeasurableSet.empty, by simp [ht0]⟩
    by_cases htS : t = μ S
    · exact ⟨S, Subset.rfl, hS, htS.symm⟩
    have ht_pos : 0 < t := pos_iff_ne_zero.mpr ht0
    have ht_lt : t < μ S := lt_of_le_of_ne ht htS
    let f : ℝ → ℝ≥0∞ := fun r => μ (S ∩ { x : Fin (n + 1) → ℝ | x 0 ≤ r })
    have hf_mono : Monotone f := fun a b hab =>
      measure_mono fun x ⟨hxS, hxa⟩ => ⟨hxS, le_trans hxa hab⟩
    let K : Set ℝ := { r : ℝ | t ≤ f r }
    have hK_nonempty : K.Nonempty := by
      have hunion : (⋃ k : ℕ, S ∩ { x : Fin (n + 1) → ℝ | x 0 ≤ (k : ℝ) }) = S := by
        ext x
        simp only [mem_iUnion, mem_inter_iff]
        constructor
        · rintro ⟨_, hxS, _⟩; exact hxS
        · intro hxS
          obtain ⟨k, hk⟩ := exists_nat_ge (x 0)
          exact ⟨k, hxS, hk⟩
      have htend : Tendsto (fun k : ℕ => f (k : ℝ)) atTop (𝓝 (μ S)) := by
        rw [← hunion]
        refine tendsto_measure_iUnion_atTop fun a b hab =>
          inter_subset_inter_right S fun x hx => ?_
        have hx' : x 0 ≤ (a : ℝ) := hx
        show x 0 ≤ (b : ℝ)
        exact le_trans hx' (Nat.cast_le.mpr hab)
      have hev : ∀ᶠ k : ℕ in atTop, t < f (k : ℝ) := htend.eventually (lt_mem_nhds ht_lt)
      rcases hev.exists with ⟨k, hk⟩
      exact ⟨(k : ℝ), hk.le⟩
    have hK_bdd : BddBelow K := by
      have hinter : (⋂ k : ℕ, S ∩ { x : Fin (n + 1) → ℝ | x 0 ≤ -(k : ℝ) }) = ∅ := by
        ext x
        simp only [mem_iInter, mem_inter_iff, mem_empty_iff_false, iff_false]
        intro h
        obtain ⟨k, hk⟩ := exists_nat_gt (-x 0)
        have h1 : x 0 ≤ -(k : ℝ) := (h k).2
        linarith
      have htend : Tendsto (fun k : ℕ => f (-(k : ℝ))) atTop (𝓝 0) := by
        rw [← measure_empty (μ := μ), ← hinter]
        refine tendsto_measure_iInter_atTop
          (fun k => (hS.inter (measurableSet_le (measurable_pi_apply 0) measurable_const)).nullMeasurableSet)
          (fun a b hab => inter_subset_inter_right S fun x hx => ?_)
          ⟨0, ne_top_of_le_ne_top hfin (measure_mono inter_subset_left)⟩
        have hx' : x 0 ≤ -(b : ℝ) := hx
        show x 0 ≤ -(a : ℝ)
        exact le_trans hx' (neg_le_neg (Nat.cast_le.mpr hab))
      have hev : ∀ᶠ k : ℕ in atTop, f (-(k : ℝ)) < t := htend.eventually (gt_mem_nhds ht_pos)
      rcases hev.exists with ⟨k, hk⟩
      refine ⟨-(k : ℝ), fun r hr => ?_⟩
      by_contra hlt
      push Not at hlt
      have h1 : f r ≤ f (-(k : ℝ)) := hf_mono hlt.le
      exact not_lt_of_ge (hr.trans h1) hk
    let r₀ : ℝ := sInf K
    let S_lt : Set (Fin (n + 1) → ℝ) := S ∩ { x | x 0 < r₀ }
    let S_eq : Set (Fin (n + 1) → ℝ) := S ∩ { x | x 0 = r₀ }
    let S_le : Set (Fin (n + 1) → ℝ) := S ∩ { x | x 0 ≤ r₀ }
    have hS_lt_meas : MeasurableSet S_lt :=
      hS.inter (measurableSet_lt (measurable_pi_apply 0) measurable_const)
    have hS_eq_meas : MeasurableSet S_eq :=
      hS.inter (measurableSet_eq_fun (measurable_pi_apply 0) measurable_const)
    have hlt_le_t : μ S_lt ≤ t := by
      have hunion : (⋃ k : ℕ, S ∩ { x : Fin (n + 1) → ℝ | x 0 ≤ r₀ - 1 / ((k : ℝ) + 1) }) = S_lt := by
        ext x
        simp only [S_lt, mem_iUnion, mem_inter_iff]
        constructor
        · rintro ⟨k, hxS, hxk⟩
          have hpos : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
          have hxk' : x 0 ≤ r₀ - 1 / ((k : ℝ) + 1) := hxk
          refine ⟨hxS, ?_⟩
          show x 0 < r₀
          linarith
        · rintro ⟨hxS, hxlt⟩
          have hxlt' : x 0 < r₀ := hxlt
          obtain ⟨k, hk⟩ := exists_nat_one_div_lt (sub_pos.mpr hxlt')
          exact ⟨k, hxS, by show x 0 ≤ r₀ - 1 / ((k : ℝ) + 1); linarith⟩
      have htend : Tendsto (fun k : ℕ => f (r₀ - 1 / ((k : ℝ) + 1))) atTop (𝓝 (μ S_lt)) := by
        rw [← hunion]
        refine tendsto_measure_iUnion_atTop fun a b hab =>
          inter_subset_inter_right S fun x hx => ?_
        have hx' : x 0 ≤ r₀ - 1 / ((a : ℝ) + 1) := hx
        have h1 : (1 : ℝ) / ((b : ℝ) + 1) ≤ 1 / ((a : ℝ) + 1) := by gcongr
        show x 0 ≤ r₀ - 1 / ((b : ℝ) + 1)
        linarith
      refine le_of_tendsto htend (Eventually.of_forall fun k => ?_)
      have hpos : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
      have hnot : r₀ - 1 / ((k : ℝ) + 1) ∉ K := fun hmem =>
        not_le_of_gt (show r₀ - 1 / ((k : ℝ) + 1) < r₀ by linarith) (csInf_le hK_bdd hmem)
      exact le_of_lt (lt_of_not_ge hnot)
    have ht_le_le : t ≤ μ S_le := by
      have hinter : (⋂ k : ℕ, S ∩ { x : Fin (n + 1) → ℝ | x 0 ≤ r₀ + 1 / ((k : ℝ) + 1) }) = S_le := by
        ext x
        simp only [S_le, mem_iInter, mem_inter_iff]
        constructor
        · intro h
          refine ⟨(h 0).1, ?_⟩
          show x 0 ≤ r₀
          refine le_of_forall_pos_le_add fun ε hε => ?_
          obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε
          have hk' : x 0 ≤ r₀ + 1 / ((k : ℝ) + 1) := (h k).2
          linarith
        · rintro ⟨hxS, hxle⟩ k
          have hpos : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
          have hxle' : x 0 ≤ r₀ := hxle
          exact ⟨hxS, by show x 0 ≤ r₀ + 1 / ((k : ℝ) + 1); linarith⟩
      have htend : Tendsto (fun k : ℕ => f (r₀ + 1 / ((k : ℝ) + 1))) atTop (𝓝 (μ S_le)) := by
        rw [← hinter]
        refine tendsto_measure_iInter_atTop
          (fun k => (hS.inter (measurableSet_le (measurable_pi_apply 0) measurable_const)).nullMeasurableSet)
          (fun a b hab => inter_subset_inter_right S fun x hx => by
            have hx' : x 0 ≤ r₀ + 1 / ((b : ℝ) + 1) := hx
            have h1 : (1 : ℝ) / ((b : ℝ) + 1) ≤ 1 / ((a : ℝ) + 1) := by gcongr
            show x 0 ≤ r₀ + 1 / ((a : ℝ) + 1)
            linarith)
          ⟨0, ne_top_of_le_ne_top hfin (measure_mono inter_subset_left)⟩
      refine ge_of_tendsto htend (Eventually.of_forall fun k => ?_)
      have hpos : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
      obtain ⟨r, hrK, hrl⟩ := exists_lt_of_csInf_lt hK_nonempty (show r₀ < r₀ + 1 / ((k : ℝ) + 1) by linarith)
      exact hrK.trans (hf_mono hrl.le)
    have hS_le_union : S_le = S_lt ∪ S_eq := by
      ext x
      simp only [S_le, S_lt, S_eq, mem_union, mem_inter_iff]
      constructor
      · rintro ⟨hxS, hle⟩
        have hle' : x 0 ≤ r₀ := hle
        rcases lt_or_eq_of_le hle' with hlt | heq
        · exact Or.inl ⟨hxS, hlt⟩
        · exact Or.inr ⟨hxS, heq⟩
      · rintro (⟨hxS, hlt⟩ | ⟨hxS, heq⟩)
        · have hlt' : x 0 < r₀ := hlt
          exact ⟨hxS, show x 0 ≤ r₀ from hlt'.le⟩
        · have heq' : x 0 = r₀ := heq
          exact ⟨hxS, show x 0 ≤ r₀ from heq'.le⟩
    have hdisj : Disjoint S_lt S_eq := by
      rw [Set.disjoint_left]
      intro x hx1 hx2
      exact ne_of_lt hx1.2 hx2.2
    have hμ_le : μ S_le = μ S_lt + μ S_eq := by
      rw [hS_le_union, measure_union hdisj hS_eq_meas]
    let ι : (Fin n → ℝ) → (Fin (n + 1) → ℝ) := fun y => Fin.cons r₀ y
    have hι_emb : MeasurableEmbedding ι := by
      refine ⟨fun y₁ y₂ h => by ext j; exact congrFun h j.succ, ?_, ?_⟩
      · refine measurable_pi_lambda _ fun i => ?_
        refine Fin.cases measurable_const (fun j => measurable_pi_apply j) i
      · intro U hU
        have hEq : ι '' U = { x : Fin (n + 1) → ℝ | x 0 = r₀ } ∩ (Fin.tail ⁻¹' U) := by
          ext x
          simp only [ι, mem_image, mem_inter_iff, mem_preimage]
          constructor
          · rintro ⟨y, hy, rfl⟩
            exact ⟨rfl, by simpa using hy⟩
          · rintro ⟨hx0, htail⟩
            refine ⟨Fin.tail x, htail, ?_⟩
            ext i
            refine Fin.cases ?_ (fun j => rfl) i
            exact hx0.symm
        rw [hEq]
        refine (measurableSet_eq_fun (measurable_pi_apply 0) measurable_const).inter ?_
        exact hU.preimage (measurable_pi_lambda _ fun j => measurable_pi_apply j.succ)
    let μ' : Measure (Fin n → ℝ) := μ.comap ι
    have hμ'_apply : ∀ U, MeasurableSet U → μ' U = μ (ι '' U) :=
      fun U hU => Measure.comap_apply ι hι_emb.injective (fun s hs => hι_emb.measurableSet_image.mpr hs) μ hU
    have hno' : NullSingletonClass μ' := by
      refine ⟨fun y => ?_⟩
      rw [hμ'_apply {y} (measurableSet_singleton y), image_singleton]
      exact measure_singleton (ι y)
    let S' : Set (Fin n → ℝ) := ι ⁻¹' S_eq
    have hS'_meas : MeasurableSet S' := hS_eq_meas.preimage hι_emb.measurable
    have hS'_img : ι '' S' = S_eq := by
      ext x
      simp only [S', ι, mem_image, mem_preimage]
      constructor
      · rintro ⟨y, hy, rfl⟩
        exact hy
      · intro hx
        refine ⟨Fin.tail x, ?_, ?_⟩
        · have heq : Fin.cons r₀ (Fin.tail x) = x := by
            ext i
            refine Fin.cases hx.2.symm (fun j => rfl) i
          simpa [heq] using hx
        · ext i
          refine Fin.cases hx.2.symm (fun j => rfl) i
    have hμ'S' : μ' S' = μ S_eq := by
      rw [hμ'_apply S' hS'_meas, hS'_img]
    have hfin' : μ' S' ≠ ⊤ := by
      rw [hμ'S']
      exact ne_top_of_le_ne_top hfin (measure_mono inter_subset_left)
    let t' : ℝ≥0∞ := t - μ S_lt
    have ht'_le : t' ≤ μ' S' := by
      rw [hμ'S']
      exact tsub_le_iff_left.mpr (by rw [← hμ_le]; exact ht_le_le)
    obtain ⟨T', hT'_sub, hT'_meas, hT'_eq⟩ :=
      exists_measurable_subset_measure_eq_pi n μ' S' hS'_meas hfin' t' ht'_le
    let T₀ : Set (Fin (n + 1) → ℝ) := ι '' T'
    have hT₀_meas : MeasurableSet T₀ := hι_emb.measurableSet_image.mpr hT'_meas
    have hT₀_sub : T₀ ⊆ S_eq := by
      rw [← hS'_img]
      exact image_mono hT'_sub
    have hT₀_μ : μ T₀ = t' := by
      rw [← hμ'_apply T' hT'_meas]
      exact hT'_eq
    refine ⟨S_lt ∪ T₀, union_subset inter_subset_left (hT₀_sub.trans inter_subset_left),
      hS_lt_meas.union hT₀_meas, ?_⟩
    rw [measure_union (hdisj.mono_right hT₀_sub) hT₀_meas, hT₀_μ, add_tsub_cancel_of_le hlt_le_t]

private lemma exists_measurable_subset_measure_eq {n : ℕ}
    (μ : Measure (EuclideanSpace ℝ (Fin n))) [NullSingletonClass μ]
    {S : Set (EuclideanSpace ℝ (Fin n))} (hS : MeasurableSet S) (hfin : μ S ≠ ⊤)
    {t : ℝ≥0∞} (ht : t ≤ μ S) :
    ∃ T ⊆ S, MeasurableSet T ∧ μ T = t := by
  let e : EuclideanSpace ℝ (Fin n) ≃ᵐ (Fin n → ℝ) :=
    (EuclideanSpace.equiv (Fin n) ℝ).toHomeomorph.toMeasurableEquiv
  let ν : Measure (Fin n → ℝ) := μ.map e
  have hno : NullSingletonClass ν := by
    refine ⟨fun y => ?_⟩
    rw [Measure.map_apply e.measurable (measurableSet_singleton y)]
    have hpre : e ⁻¹' {y} = {e.symm y} := by
      ext x
      simp [e.eq_symm_apply]
    rw [hpre]
    exact measure_singleton (e.symm y)
  have heS_meas : MeasurableSet (e '' S) := e.measurableSet_image.mpr hS
  have hν_eq : ∀ U, MeasurableSet U → ν U = μ (e ⁻¹' U) :=
    fun U hU => Measure.map_apply e.measurable hU
  have hνS : ν (e '' S) = μ S := by
    rw [hν_eq (e '' S) heS_meas, preimage_image_eq S e.injective]
  obtain ⟨T', hT'_sub, hT'_meas, hT'_eq⟩ :=
    exists_measurable_subset_measure_eq_pi n ν (e '' S) heS_meas (hνS ▸ hfin) t (hνS ▸ ht)
  refine ⟨e ⁻¹' T', ?_, hT'_meas.preimage e.measurable, ?_⟩
  · intro x hx
    rcases hT'_sub hx with ⟨y, hy, hyx⟩
    exact e.injective hyx ▸ hy
  · rw [← hν_eq T' hT'_meas, hT'_eq]

private lemma exists_fin_partition_le_aux {n : ℕ}
    (μ : Measure (EuclideanSpace ℝ (Fin n))) [NullSingletonClass μ]
    {c : ℝ≥0∞} (hc0 : 0 < c) (hctop : c ≠ ⊤) :
    ∀ (m : ℕ) (S : Set (EuclideanSpace ℝ (Fin n))),
      MeasurableSet S → μ S ≤ (m : ℝ≥0∞) * c →
      ∃ (N : ℕ) (E : Fin N → Set (EuclideanSpace ℝ (Fin n))),
        (∀ j, E j ⊆ S ∧ MeasurableSet (E j) ∧ μ (E j) ≤ c) ∧
        S ⊆ ⋃ j, E j ∧
        (N : ℝ≥0∞) * c ≤ μ S + c
  | 0, S, hS, hm => by
    have hle : μ S ≤ c := hm.trans (by simp)
    refine ⟨1, fun _ => S, fun _ => ⟨Subset.rfl, hS, hle⟩, ?_, by simp⟩
    intro x hx
    exact mem_iUnion.mpr ⟨0, hx⟩
  | m + 1, S, hS, hm => by
    by_cases hle : μ S ≤ c
    · refine ⟨1, fun _ => S, fun _ => ⟨Subset.rfl, hS, hle⟩, ?_, by simp⟩
      intro x hx
      exact mem_iUnion.mpr ⟨0, hx⟩
    · have hc_lt : c < μ S := lt_of_not_ge hle
      have hfin : μ S ≠ ⊤ :=
        ne_top_of_le_ne_top (ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) hctop) hm
      obtain ⟨T, hT_sub, hT_meas, hT_eq⟩ :=
        exists_measurable_subset_measure_eq μ hS hfin hc_lt.le
      let S' := S \ T
      have hS'_meas : MeasurableSet S' := hS.diff hT_meas
      have hμ_add : μ S' + c = μ S := by
        rw [← hT_eq, ← measure_union disjoint_sdiff_self_left hT_meas, sdiff_union_of_subset hT_sub]
      have hS'_le : μ S' ≤ (m : ℝ≥0∞) * c := by
        have h1 : μ S' + c ≤ (m : ℝ≥0∞) * c + c := by
          rw [hμ_add]
          simpa [Nat.cast_add, add_mul] using hm
        exact (ENNReal.add_le_add_iff_right hctop).mp h1
      obtain ⟨N', E', hE'_prop, hE'_cov, hE'_sum⟩ :=
        exists_fin_partition_le_aux μ hc0 hctop m S' hS'_meas hS'_le
      refine ⟨N' + 1, Fin.cons T E', ?_, ?_, ?_⟩
      · intro j
        refine Fin.cases ⟨hT_sub, hT_meas, hT_eq.le⟩ (fun i => ?_) j
        rcases hE'_prop i with ⟨h1, h2, h3⟩
        exact ⟨h1.trans sdiff_subset, h2, h3⟩
      · intro x hx
        by_cases hxT : x ∈ T
        · exact mem_iUnion.mpr ⟨0, hxT⟩
        · obtain ⟨i, hi⟩ := mem_iUnion.mp (hE'_cov ⟨hx, hxT⟩)
          exact mem_iUnion.mpr ⟨i.succ, hi⟩
      · calc
          ((N' + 1 : ℕ) : ℝ≥0∞) * c = (N' : ℝ≥0∞) * c + c := by
            rw [Nat.cast_add, Nat.cast_one, add_mul, one_mul]
          _ ≤ (μ S' + c) + c := add_le_add hE'_sum le_rfl
          _ = μ S + c := by rw [hμ_add]

private lemma exists_fin_partition_le {n : ℕ}
    (μ : Measure (EuclideanSpace ℝ (Fin n))) [NullSingletonClass μ]
    {S : Set (EuclideanSpace ℝ (Fin n))} (hS : MeasurableSet S) (hfin : μ S ≠ ⊤)
    {c : ℝ≥0∞} (hc0 : 0 < c) (hctop : c ≠ ⊤) :
    ∃ (N : ℕ) (E : Fin N → Set (EuclideanSpace ℝ (Fin n))),
      (∀ j, E j ⊆ S ∧ MeasurableSet (E j) ∧ μ (E j) ≤ c) ∧
      S ⊆ ⋃ j, E j ∧
      (N : ℝ≥0∞) * c ≤ μ S + c := by
  have hc_real : 0 < c.toReal := ENNReal.toReal_pos hc0.ne' hctop
  obtain ⟨m, hm⟩ := exists_nat_gt ((μ S).toReal / c.toReal)
  have hle : μ S ≤ (m : ℝ≥0∞) * c := by
    rw [← ENNReal.ofReal_toReal hfin, ← ENNReal.ofReal_toReal hctop,
      ← ENNReal.ofReal_natCast m, ← ENNReal.ofReal_mul (Nat.cast_nonneg m)]
    refine ENNReal.ofReal_le_ofReal ?_
    exact (div_lt_iff₀ hc_real).mp hm |>.le
  exact exists_fin_partition_le_aux μ hc0 hctop m S hS hle

private lemma tsum_range_le_sum {α β : Type*} [Fintype α] (f : α → β) (g : β → ℝ≥0∞) :
    ∑' y : Set.range f, g y.1 ≤ ∑ x : α, g (f x) := by
  classical
  let h : Set.range f → α := fun y => Classical.choose y.2
  have hh_spec : ∀ y : Set.range f, f (h y) = y.1 := fun y => Classical.choose_spec y.2
  have hh_inj : Function.Injective h := by
    intro y₁ y₂ heq
    apply Subtype.ext
    rw [← hh_spec y₁, ← hh_spec y₂, heq]
  calc
    ∑' y : Set.range f, g y.1
        = ∑' y : Set.range f, g (f (h y)) := by
          congr 1; ext y; rw [hh_spec y]
    _ ≤ ∑' x : α, g (f x) := ENNReal.tsum_comp_le_tsum_of_injective hh_inj (fun x => g (f x))
    _ = ∑ x : α, g (f x) := tsum_fintype _

private lemma case_top {n : ℕ} (μ : Measure (EuclideanSpace ℝ (Fin n)))
    (hsingle : ∀ x, μ {x} = ⊤) :
    ∃ (φ : ℝ≥0 → ℝ≥0∞) (𝒞 : Set (Set (EuclideanSpace ℝ (Fin n)))),
      (∀ C ∈ 𝒞, MeasurableSet C) ∧
      (∀ (Λ : EuclideanSpace ℝ (Fin n) ≃ᵢ EuclideanSpace ℝ (Fin n))
        (C : Set (EuclideanSpace ℝ (Fin n))), C ∈ 𝒞 → Λ '' C ∈ 𝒞) ∧
      ∀ A : Set (EuclideanSpace ℝ (Fin n)), MeasurableSet A →
        μ A = hausdorffGauge φ 𝒞 A := by
  refine ⟨fun _ => 0, ∅, fun _ h => False.elim h, fun _ _ h => False.elim h, fun A _ => ?_⟩
  rcases A.eq_empty_or_nonempty with rfl | ⟨x, hx⟩
  · rw [measure_empty, hausdorffGauge_empty]
  · have hμA : μ A = ⊤ := eq_top_iff.mpr (by rw [← hsingle x]; exact measure_mono (singleton_subset_iff.mpr hx))
    have hHG : hausdorffGauge (fun _ => (0 : ℝ≥0∞)) (∅ : Set (Set (EuclideanSpace ℝ (Fin n)))) A = ⊤ := by
      refine eq_top_iff.mpr (le_iSup₂_of_le (1 : ℝ) zero_lt_one ?_)
      refine le_iInf fun s => le_iInf fun _ => le_iInf fun hs_sub => le_iInf fun _ => le_iInf fun hcov => ?_
      have hs_emp : s = ∅ := subset_empty_iff.mp hs_sub
      subst hs_emp
      have := hcov hx
      simp at this
    rw [hμA, hHG]

private lemma case_pos_lt_top {n : ℕ} (μ : Measure (EuclideanSpace ℝ (Fin n)))
    (a : ℝ≥0∞) (ha0 : 0 < a) (hatop : a ≠ ⊤) (hsingle : ∀ x, μ {x} = a) :
    ∃ (φ : ℝ≥0 → ℝ≥0∞) (𝒞 : Set (Set (EuclideanSpace ℝ (Fin n)))),
      (∀ C ∈ 𝒞, MeasurableSet C) ∧
      (∀ (Λ : EuclideanSpace ℝ (Fin n) ≃ᵢ EuclideanSpace ℝ (Fin n))
        (C : Set (EuclideanSpace ℝ (Fin n))), C ∈ 𝒞 → Λ '' C ∈ 𝒞) ∧
      ∀ A : Set (EuclideanSpace ℝ (Fin n)), MeasurableSet A →
        μ A = hausdorffGauge φ 𝒞 A := by
  let 𝒞 : Set (Set (EuclideanSpace ℝ (Fin n))) := Set.range (fun x => ({x} : Set (EuclideanSpace ℝ (Fin n))))
  refine ⟨fun _ => a, 𝒞, ?_, ?_, fun A _ => ?_⟩
  · rintro C ⟨x, rfl⟩
    exact measurableSet_singleton x
  · rintro Λ C ⟨x, rfl⟩
    exact ⟨Λ x, by simp⟩
  · by_cases hcnt : A.Countable
    · have hμA : μ A = ∑' _ : A, a := by
        have h1 : A = ⋃ x ∈ A, ({x} : Set (EuclideanSpace ℝ (Fin n))) := by
          ext y; simp
        conv_lhs => rw [h1]
        rw [measure_biUnion hcnt (fun x _ y _ hxy => disjoint_singleton.mpr hxy)
          (fun x _ => measurableSet_singleton x)]
        simp_rw [hsingle]
      apply le_antisymm
      · refine le_iSup₂_of_le (1 : ℝ) zero_lt_one ?_
        refine le_iInf fun s => le_iInf fun _ => le_iInf fun hs_sub => le_iInf fun _ => le_iInf fun hcov => ?_
        rw [hμA]
        have hmem : ∀ x : A, ({x.1} : Set (EuclideanSpace ℝ (Fin n))) ∈ s := by
          intro x
          rcases mem_iUnion₂.mp (hcov x.2) with ⟨C, hCs, hxC⟩
          rcases hs_sub hCs with ⟨y, rfl⟩
          have : x.1 = y := mem_singleton_iff.mp hxC
          subst this
          exact hCs
        let g : A → s := fun x => ⟨{x.1}, hmem x⟩
        have hg_inj : Function.Injective g := by
          intro x y hxy
          have : ({x.1} : Set _) = {y.1} := congrArg Subtype.val hxy
          exact Subtype.ext (singleton_injective this)
        exact ENNReal.tsum_comp_le_tsum_of_injective hg_inj (fun _ => a)
      · refine iSup₂_le fun δ hδ => ?_
        let s : Set (Set (EuclideanSpace ℝ (Fin n))) := (fun x => ({x} : Set _)) '' A
        refine iInf_le_of_le s ?_
        refine iInf_le_of_le (hcnt.image _) ?_
        refine iInf_le_of_le (fun C hC => by rcases hC with ⟨x, _, rfl⟩; exact ⟨x, rfl⟩) ?_
        refine iInf_le_of_le (fun C hC => by
          rcases hC with ⟨x, _, rfl⟩
          simp [ENNReal.ofReal_pos.mpr hδ]) ?_
        refine iInf_le_of_le (fun x hx => mem_iUnion₂.mpr ⟨{x}, ⟨x, hx, rfl⟩, mem_singleton x⟩) ?_
        rw [hμA]
        let e : A ≃ s :=
          { toFun := fun x => ⟨{x.1}, ⟨x.1, x.2, rfl⟩⟩
            invFun := fun C => ⟨Classical.choose C.2, (Classical.choose_spec C.2).1⟩
            left_inv := fun x => Subtype.ext (singleton_injective (Classical.choose_spec (⟨x.1, x.2, rfl⟩ : ({x.1} : Set _) ∈ s)).2)
            right_inv := fun C => Subtype.ext (Classical.choose_spec C.2).2 }
        exact (Equiv.tsum_eq e (fun _ => a)).symm.le
    · have hμA : μ A = ⊤ := by
        have hinf : A.Infinite := fun hfin => hcnt hfin.countable
        have htop_mul : ∀ M : ℝ≥0∞, M ≠ ⊤ → M ≤ μ A := by
          intro M hM
          have ha_real : 0 < a.toReal := ENNReal.toReal_pos ha0.ne' hatop
          obtain ⟨N, hN⟩ := exists_nat_gt (M.toReal / a.toReal)
          obtain ⟨F, hFA, hFcard⟩ := hinf.exists_subset_card_eq N
          have hμF : μ (F : Set (EuclideanSpace ℝ (Fin n))) = (N : ℝ≥0∞) * a := by
            let Fs : Set (EuclideanSpace ℝ (Fin n)) := ↑F
            have hF_eq : Fs = ⋃ x ∈ Fs, ({x} : Set _) := by
              ext y; simp [Fs]
            have hdisj : Set.PairwiseDisjoint Fs (fun x => ({x} : Set _)) :=
              fun x _ y _ hxy => disjoint_singleton.mpr hxy
            change μ Fs = (N : ℝ≥0∞) * a
            conv_lhs => rw [hF_eq]
            rw [measure_biUnion F.finite_toSet.countable hdisj
              (fun x _ => measurableSet_singleton x)]
            simp [hsingle, hFcard]
          calc
            M = ENNReal.ofReal M.toReal := (ENNReal.ofReal_toReal hM).symm
            _ ≤ ENNReal.ofReal ((N : ℝ) * a.toReal) :=
                ENNReal.ofReal_le_ofReal ((div_lt_iff₀ ha_real).mp hN).le
            _ = (N : ℝ≥0∞) * a := by
                rw [ENNReal.ofReal_mul (Nat.cast_nonneg N), ENNReal.ofReal_natCast,
                  ENNReal.ofReal_toReal hatop]
            _ = μ (F : Set _) := hμF.symm
            _ ≤ μ A := measure_mono hFA
        by_contra hne
        have hlt : μ A < μ A + 1 := ENNReal.lt_add_right hne one_ne_zero
        have hle := htop_mul (μ A + 1) (ENNReal.add_ne_top.mpr ⟨hne, ENNReal.one_ne_top⟩)
        exact not_lt_of_ge hle hlt
      have hHG : hausdorffGauge (fun _ => a) 𝒞 A = ⊤ := by
        refine eq_top_iff.mpr (le_iSup₂_of_le (1 : ℝ) zero_lt_one ?_)
        refine le_iInf fun s => le_iInf fun hs_cnt => le_iInf fun hs_sub =>
          le_iInf fun _ => le_iInf fun hcov => ?_
        exfalso
        have hucnt : (⋃ C ∈ s, C).Countable := by
          refine hs_cnt.biUnion fun C hCs => ?_
          rcases hs_sub hCs with ⟨x, rfl⟩
          exact countable_singleton x
        exact hcnt (hucnt.mono hcov)
      rw [hμA, hHG]

private lemma case_zero_dim_zero (μ : Measure (EuclideanSpace ℝ (Fin 0)))
    (hsingle : ∀ x, μ {x} = 0) :
    ∃ (φ : ℝ≥0 → ℝ≥0∞) (𝒞 : Set (Set (EuclideanSpace ℝ (Fin 0)))),
      (∀ C ∈ 𝒞, MeasurableSet C) ∧
      (∀ (Λ : EuclideanSpace ℝ (Fin 0) ≃ᵢ EuclideanSpace ℝ (Fin 0))
        (C : Set (EuclideanSpace ℝ (Fin 0))), C ∈ 𝒞 → Λ '' C ∈ 𝒞) ∧
      ∀ A : Set (EuclideanSpace ℝ (Fin 0)), MeasurableSet A →
        μ A = hausdorffGauge φ 𝒞 A := by
  have : NullSingletonClass μ := ⟨hsingle⟩
  let 𝒞 : Set (Set (EuclideanSpace ℝ (Fin 0))) := Set.range (fun x => ({x} : Set _))
  refine ⟨fun _ => 0, 𝒞, ?_, ?_, fun A _ => ?_⟩
  · rintro C ⟨x, rfl⟩; exact measurableSet_singleton x
  · rintro Λ C ⟨x, rfl⟩; exact ⟨Λ x, by simp⟩
  · have hμA : μ A = 0 := (Set.subsingleton_of_subsingleton (s := A)).measure_zero μ
    rw [hμA]
    refine le_antisymm zero_le (iSup₂_le fun δ hδ => ?_)
    let s : Set (Set (EuclideanSpace ℝ (Fin 0))) := (fun x => ({x} : Set _)) '' A
    refine iInf_le_of_le s ?_
    refine iInf_le_of_le ((Set.subsingleton_of_subsingleton (s := A)).countable.image _) ?_
    refine iInf_le_of_le (fun C hC => by rcases hC with ⟨x, _, rfl⟩; exact ⟨x, rfl⟩) ?_
    refine iInf_le_of_le (fun C hC => by
      rcases hC with ⟨x, _, rfl⟩; simp [ENNReal.ofReal_pos.mpr hδ]) ?_
    refine iInf_le_of_le (fun x hx => mem_iUnion₂.mpr ⟨{x}, ⟨x, hx, rfl⟩, mem_singleton x⟩) ?_
    simp

private noncomputable def cubeGauge (n : ℕ) : ℝ≥0 → ℝ≥0∞ :=
  fun r => (r : ℝ≥0∞) ^ (n + 1)

private noncomputable def cubeFamily {n : ℕ} (μ : Measure (EuclideanSpace ℝ (Fin n))) :
    Set (Set (EuclideanSpace ℝ (Fin n))) :=
  { C | C.Nonempty ∧ Bornology.IsBounded C ∧ MeasurableSet C ∧
    μ C ≤ cubeGauge n (Metric.ediam C).toNNReal }

private lemma case_zero_dim_pos_bdd {n : ℕ} (hn : 0 < n)
    (μ : Measure (EuclideanSpace ℝ (Fin n))) [NullSingletonClass μ]
    (B : Set (EuclideanSpace ℝ (Fin n))) (hB : MeasurableSet B)
    (hBbdd : Bornology.IsBounded B) (hBfin : μ B ≠ ⊤) :
    hausdorffGauge (cubeGauge n) (cubeFamily μ) B ≤ μ B := by
  let φ : ℝ≥0 → ℝ≥0∞ := cubeGauge n
  let 𝒞 : Set (Set (EuclideanSpace ℝ (Fin n))) := cubeFamily μ
  change hausdorffGauge φ 𝒞 B ≤ μ B
  refine iSup₂_le fun δ hδ => ?_
  refine ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_
  obtain ⟨R, hR⟩ := hBbdd.subset_closedBall (0 : EuclideanSpace ℝ (Fin n))
  let L : ℝ := max R 0 + 1
  have hL_pos : 0 < L := by positivity
  have hB_box : ∀ x ∈ B, ∀ i : Fin n, -L ≤ x i ∧ x i < L := by
    intro x hx i
    have hnorm : ‖x‖ ≤ R := by simpa [Metric.mem_closedBall, dist_zero_right] using hR hx
    have hcoord : |x i| ≤ ‖x‖ := PiLp.norm_apply_le x i
    have habs : |x i| < L := lt_of_le_of_lt (hcoord.trans hnorm) (by dsimp [L]; linarith [le_max_left R 0])
    exact ⟨by linarith [neg_abs_le (x i)], by linarith [le_abs_self (x i)]⟩
  have hsn_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn)
  let K₁ : ℝ := 2 * Real.sqrt (n : ℝ) * L / δ
  let K₂ : ℝ := (2 * Real.sqrt (n : ℝ) * L) ^ (n + 1) / (ε : ℝ)
  obtain ⟨k, hk⟩ := exists_nat_gt (max (max K₁ K₂) 1)
  have hk_pos_real : (0 : ℝ) < (k : ℝ) := lt_of_lt_of_le zero_lt_one ((le_max_right _ _).trans hk.le)
  let h : ℝ := 2 * L / (k : ℝ)
  have hh_pos : 0 < h := by positivity
  let r : ℝ := Real.sqrt (n : ℝ) * h
  have hr_pos : 0 < r := mul_pos hsn_pos hh_pos
  have hr_lt_δ : r < δ := by
    have hk1 : K₁ < (k : ℝ) := lt_of_le_of_lt ((le_max_left _ _).trans (le_max_left _ _)) hk
    have hmul : 2 * Real.sqrt (n : ℝ) * L < (k : ℝ) * δ := (div_lt_iff₀ hδ).mp hk1
    have : r = 2 * Real.sqrt (n : ℝ) * L / (k : ℝ) := by dsimp [r, h]; ring
    rw [this, div_lt_iff₀ hk_pos_real]
    linarith
  have herr_le : (k : ℝ) ^ n * r ^ (n + 1) ≤ (ε : ℝ) := by
    have hk2 : K₂ < (k : ℝ) := lt_of_le_of_lt ((le_max_right _ _).trans (le_max_left _ _)) hk
    have hε_pos : (0 : ℝ) < (ε : ℝ) := NNReal.coe_pos.mpr hε
    have hmul : (2 * Real.sqrt (n : ℝ) * L) ^ (n + 1) < (k : ℝ) * (ε : ℝ) :=
      (div_lt_iff₀ hε_pos).mp hk2
    have heq : (k : ℝ) ^ n * r ^ (n + 1) = (2 * Real.sqrt (n : ℝ) * L) ^ (n + 1) / (k : ℝ) := by
      have hr_eq : r = (2 * Real.sqrt (n : ℝ) * L) / (k : ℝ) := by dsimp [r, h]; ring
      rw [hr_eq, div_pow, pow_succ]
      field_simp [hk_pos_real.ne']
      ring
    rw [heq, div_le_iff₀ hk_pos_real]
    linarith
  let Q : (Fin n → Fin k) → Set (EuclideanSpace ℝ (Fin n)) := fun q =>
    { x | ∀ i : Fin n, -L + h * (q i : ℝ) ≤ x i ∧ x i < -L + h * ((q i : ℝ) + 1) }
  have hQ_meas : ∀ q, MeasurableSet (Q q) := by
    intro q
    have hEq : Q q = ⋂ i : Fin n,
        ({ x : EuclideanSpace ℝ (Fin n) | -L + h * (q i : ℝ) ≤ x i } ∩
         { x : EuclideanSpace ℝ (Fin n) | x i < -L + h * ((q i : ℝ) + 1) }) := by
      ext x; simp [Q]
    rw [hEq]
    refine MeasurableSet.iInter fun i => ?_
    have hcoord_meas : Measurable (fun x : EuclideanSpace ℝ (Fin n) => x i) :=
      (EuclideanSpace.proj i).continuous.measurable
    exact (measurableSet_le measurable_const hcoord_meas).inter
      (measurableSet_lt hcoord_meas measurable_const)
  have hQ_disj : Pairwise (fun q₁ q₂ => Disjoint (Q q₁) (Q q₂)) := by
    intro q₁ q₂ hne
    rw [Set.disjoint_left]
    intro x hx₁ hx₂
    have hex : ∃ i, q₁ i ≠ q₂ i := by
      by_contra hall
      push Not at hall
      exact hne (funext hall)
    rcases hex with ⟨i, hi⟩
    rcases lt_or_gt_of_ne hi with hlt | hgt
    · have h1 : (q₁ i : ℝ) + 1 ≤ (q₂ i : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hlt
      have h2 := (hx₁ i).2
      have h3 := (hx₂ i).1
      nlinarith
    · have h1 : (q₂ i : ℝ) + 1 ≤ (q₁ i : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hgt
      have h2 := (hx₂ i).2
      have h3 := (hx₁ i).1
      nlinarith
  have hB_cov_Q : B ⊆ ⋃ q : Fin n → Fin k, B ∩ Q q := by
    intro x hx
    have hidx : ∀ i : Fin n, ∃ j : Fin k,
        -L + h * (j : ℝ) ≤ x i ∧ x i < -L + h * ((j : ℝ) + 1) := by
      intro i
      obtain ⟨hlo, hhi⟩ := hB_box x hx i
      have hnonneg : 0 ≤ (x i + L) / h := div_nonneg (by linarith) hh_pos.le
      have hlt_k : (x i + L) / h < (k : ℝ) := by
        rw [div_lt_iff₀ hh_pos]
        have : (k : ℝ) * h = 2 * L := by dsimp [h]; field_simp [hk_pos_real.ne']
        linarith
      let jnat : ℕ := Nat.floor ((x i + L) / h)
      have hj_lt : jnat < k := by
        exact_mod_cast lt_of_le_of_lt (Nat.floor_le hnonneg) hlt_k
      refine ⟨⟨jnat, hj_lt⟩, ?_, ?_⟩
      · have h1 : (jnat : ℝ) ≤ (x i + L) / h := Nat.floor_le hnonneg
        have h2 := (le_div_iff₀ hh_pos).mp h1
        linarith
      · have h1 : (x i + L) / h < (jnat : ℝ) + 1 := Nat.lt_floor_add_one _
        have h2 := (div_lt_iff₀ hh_pos).mp h1
        linarith
    choose q hq using hidx
    exact mem_iUnion.mpr ⟨q, hx, hq⟩
  let c : ℝ≥0∞ := (ENNReal.ofReal r) ^ (n + 1)
  have hc0 : 0 < c := ENNReal.pow_pos (ENNReal.ofReal_pos.mpr hr_pos) _
  have hctop : c ≠ ⊤ := ENNReal.pow_ne_top ENNReal.ofReal_ne_top
  have hpart : ∀ q : Fin n → Fin k,
      ∃ (N : ℕ) (E : Fin N → Set (EuclideanSpace ℝ (Fin n))),
        (∀ j, E j ⊆ B ∩ Q q ∧ MeasurableSet (E j) ∧ μ (E j) ≤ c) ∧
        B ∩ Q q ⊆ ⋃ j, E j ∧
        (N : ℝ≥0∞) * c ≤ μ (B ∩ Q q) + c := fun q =>
    exists_fin_partition_le μ (hB.inter (hQ_meas q))
      (ne_top_of_le_ne_top hBfin (measure_mono inter_subset_left)) hc0 hctop
  choose N E hE_prop hE_cov hE_sum using hpart
  let c₀ : (Fin n → Fin k) → EuclideanSpace ℝ (Fin n) :=
    fun q => WithLp.toLp 2 (fun i => -L + h * (q i : ℝ))
  let c₁ : (Fin n → Fin k) → EuclideanSpace ℝ (Fin n) :=
    fun q => WithLp.toLp 2 (fun i => -L + h * ((q i : ℝ) + 1))
  let C : (Σ q : Fin n → Fin k, Fin (N q)) → Set (EuclideanSpace ℝ (Fin n)) :=
    fun p => E p.1 p.2 ∪ {c₀ p.1, c₁ p.1}
  have hC_ediam : ∀ p, Metric.ediam (C p) = ENNReal.ofReal r := by
    intro p
    apply le_antisymm
    · refine Metric.ediam_le_of_forall_dist_le fun x hx y hy => ?_
      have hbox : ∀ z ∈ C p, ∀ i : Fin n,
          -L + h * (p.1 i : ℝ) ≤ z i ∧ z i ≤ -L + h * ((p.1 i : ℝ) + 1) := by
        intro z hz i
        rcases hz with hzE | hz0 | hz1
        · have hzQ := ((hE_prop p.1 p.2).1 hzE).2 i
          exact ⟨hzQ.1, hzQ.2.le⟩
        · rw [mem_singleton_iff.mp hz0]
          change -L + h * (p.1 i : ℝ) ≤ -L + h * (p.1 i : ℝ) ∧
            -L + h * (p.1 i : ℝ) ≤ -L + h * ((p.1 i : ℝ) + 1)
          exact ⟨le_rfl, by linarith⟩
        · rw [mem_singleton_iff.mp hz1]
          change -L + h * (p.1 i : ℝ) ≤ -L + h * ((p.1 i : ℝ) + 1) ∧
            -L + h * ((p.1 i : ℝ) + 1) ≤ -L + h * ((p.1 i : ℝ) + 1)
          exact ⟨by linarith, le_rfl⟩
      rw [EuclideanSpace.dist_eq]
      have hsum_le : ∑ i : Fin n, dist (x i) (y i) ^ 2 ≤ (n : ℝ) * h ^ 2 := by
        calc
          ∑ i : Fin n, dist (x i) (y i) ^ 2
              ≤ ∑ _i : Fin n, h ^ 2 := by
                refine Finset.sum_le_sum fun i _ => ?_
                have hxi := hbox x hx i
                have hyi := hbox y hy i
                rw [Real.dist_eq, sq_abs]
                have habs : |x i - y i| ≤ h := abs_le.mpr ⟨by linarith, by linarith⟩
                nlinarith [abs_nonneg (x i - y i), sq_abs (x i - y i)]
          _ = (n : ℝ) * h ^ 2 := by simp
      calc
        √(∑ i : Fin n, dist (x i) (y i) ^ 2)
            ≤ √((n : ℝ) * h ^ 2) := Real.sqrt_le_sqrt hsum_le
        _ = r := by
            rw [Real.sqrt_mul (Nat.cast_nonneg n), Real.sqrt_sq hh_pos.le]
    · have hdist : dist (c₀ p.1) (c₁ p.1) = r := by
        rw [EuclideanSpace.dist_eq]
        have hterm : ∀ i : Fin n, dist (c₀ p.1 i) (c₁ p.1 i) ^ 2 = h ^ 2 := by
          intro i
          change dist (-L + h * (p.1 i : ℝ)) (-L + h * ((p.1 i : ℝ) + 1)) ^ 2 = h ^ 2
          rw [Real.dist_eq]
          have : (-L + h * (p.1 i : ℝ)) - (-L + h * ((p.1 i : ℝ) + 1)) = -h := by ring
          rw [this, abs_neg, abs_of_pos hh_pos]
        simp only [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        rw [Real.sqrt_mul (Nat.cast_nonneg n), Real.sqrt_sq hh_pos.le]
      rw [← hdist, ← edist_dist]
      exact Metric.edist_le_ediam_of_mem (Or.inr (Or.inl rfl)) (Or.inr (Or.inr rfl))
  have hC_φ : ∀ p, φ (Metric.ediam (C p)).toNNReal = c := by
    intro p
    simp only [φ, cubeGauge, hC_ediam p, c]
    rw [ENNReal.coe_toNNReal ENNReal.ofReal_ne_top]
  have hC_mem : ∀ p, C p ∈ 𝒞 := by
    intro p
    refine ⟨⟨c₀ p.1, Or.inr (Or.inl rfl)⟩, ?_, ?_, ?_⟩
    · rw [Metric.isBounded_iff_ediam_ne_top, hC_ediam p]
      exact ENNReal.ofReal_ne_top
    · exact (hE_prop p.1 p.2).2.1.union
        ((measurableSet_singleton _).union (measurableSet_singleton _))
    · change μ (C p) ≤ φ (Metric.ediam (C p)).toNNReal
      rw [hC_φ p]
      have hμ_pair : μ ({c₀ p.1, c₁ p.1} : Set _) = 0 :=
        (Set.toFinite _).measure_zero μ
      calc
        μ (C p) ≤ μ (E p.1 p.2) + μ {c₀ p.1, c₁ p.1} := measure_union_le _ _
        _ = μ (E p.1 p.2) := by rw [hμ_pair, add_zero]
        _ ≤ c := (hE_prop p.1 p.2).2.2
  let s : Set (Set (EuclideanSpace ℝ (Fin n))) := Set.range C
  refine iInf_le_of_le s ?_
  refine iInf_le_of_le (Set.countable_range C) ?_
  refine iInf_le_of_le (by rintro D ⟨p, rfl⟩; exact hC_mem p) ?_
  refine iInf_le_of_le (by
    rintro D ⟨p, rfl⟩
    rw [hC_ediam p]
    exact (ENNReal.ofReal_lt_ofReal_iff hδ).mpr hr_lt_δ) ?_
  refine iInf_le_of_le (by
    intro x hx
    rcases mem_iUnion.mp (hB_cov_Q hx) with ⟨q, hxq⟩
    rcases mem_iUnion.mp (hE_cov q hxq) with ⟨j, hxj⟩
    exact mem_iUnion₂.mpr ⟨C ⟨q, j⟩, ⟨⟨q, j⟩, rfl⟩, Or.inl hxj⟩) ?_
  calc
    ∑' D : s, φ (Metric.ediam D.1).toNNReal
        ≤ ∑ p : (Σ q : Fin n → Fin k, Fin (N q)), φ (Metric.ediam (C p)).toNNReal :=
          tsum_range_le_sum C (fun D => φ (Metric.ediam D).toNNReal)
    _ = ∑ q : Fin n → Fin k, ∑ _j : Fin (N q), c := by
          simp_rw [hC_φ]
          rw [Fintype.sum_sigma]
    _ = ∑ q : Fin n → Fin k, (N q : ℝ≥0∞) * c := by
          simp
    _ ≤ ∑ q : Fin n → Fin k, (μ (B ∩ Q q) + c) :=
          Finset.sum_le_sum fun q _ => hE_sum q
    _ = (∑ q : Fin n → Fin k, μ (B ∩ Q q)) + (Fintype.card (Fin n → Fin k) : ℝ≥0∞) * c := by
          rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    _ ≤ μ B + (ε : ℝ≥0∞) := by
          refine add_le_add ?_ ?_
          · have hdisj' : Set.PairwiseDisjoint (↑(Finset.univ : Finset (Fin n → Fin k)) :
                Set (Fin n → Fin k)) (fun q => B ∩ Q q) :=
              fun q₁ _ q₂ _ hne => (hQ_disj hne).mono inter_subset_right inter_subset_right
            rw [← measure_biUnion_finset hdisj' (fun q _ => hB.inter (hQ_meas q))]
            exact measure_mono (iUnion₂_subset fun _ _ => inter_subset_left)
          · rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
            have hk_pow : ((k ^ n : ℕ) : ℝ≥0∞) = ENNReal.ofReal ((k : ℝ) ^ n) := by
              rw [ENNReal.ofReal_pow (Nat.cast_nonneg k), ENNReal.ofReal_natCast, Nat.cast_pow]
            have hc_eq : c = ENNReal.ofReal (r ^ (n + 1)) := by
              dsimp [c]
              rw [ENNReal.ofReal_pow hr_pos.le]
            rw [hk_pow, hc_eq, ← ENNReal.ofReal_mul (pow_nonneg (Nat.cast_nonneg k) n)]
            exact (ENNReal.ofReal_le_ofReal herr_le).trans (by rw [ENNReal.ofReal_coe_nnreal])

private lemma case_zero_dim_pos {n : ℕ} (hn : 0 < n)
    (μ : Measure (EuclideanSpace ℝ (Fin n)))
    (hinv : ∀ (Λ : EuclideanSpace ℝ (Fin n) ≃ᵢ EuclideanSpace ℝ (Fin n))
      (A : Set (EuclideanSpace ℝ (Fin n))), MeasurableSet A → μ (Λ '' A) = μ A)
    (hsingle : ∀ x, μ {x} = 0) :
    ∃ (φ : ℝ≥0 → ℝ≥0∞) (𝒞 : Set (Set (EuclideanSpace ℝ (Fin n)))),
      (∀ C ∈ 𝒞, MeasurableSet C) ∧
      (∀ (Λ : EuclideanSpace ℝ (Fin n) ≃ᵢ EuclideanSpace ℝ (Fin n))
        (C : Set (EuclideanSpace ℝ (Fin n))), C ∈ 𝒞 → Λ '' C ∈ 𝒞) ∧
      ∀ A : Set (EuclideanSpace ℝ (Fin n)), MeasurableSet A →
        μ A = hausdorffGauge φ 𝒞 A := by
  have : NullSingletonClass μ := ⟨hsingle⟩
  refine ⟨cubeGauge n, cubeFamily μ, fun C hC => hC.2.2.1, ?_, fun A hA => ?_⟩
  · intro Λ C ⟨hne, hbdd, hmeas, hle⟩
    refine ⟨hne.image Λ, ?_, Λ.toHomeomorph.measurableEmbedding.measurableSet_image.mpr hmeas, ?_⟩
    · rw [Metric.isBounded_iff_ediam_ne_top] at hbdd ⊢
      rw [Λ.isometry.ediam_image]
      exact hbdd
    · rw [hinv Λ C hmeas, Λ.isometry.ediam_image]
      exact hle
  · apply le_antisymm
    · refine le_iSup₂_of_le (1 : ℝ) zero_lt_one ?_
      refine le_iInf fun s => le_iInf fun hs_cnt => le_iInf fun hs_sub =>
        le_iInf fun _ => le_iInf fun hcov => ?_
      calc
        μ A ≤ μ (⋃ C ∈ s, C) := measure_mono hcov
        _ ≤ ∑' C : s, μ C.1 := measure_biUnion_le μ hs_cnt (fun C => C)
        _ ≤ ∑' C : s, cubeGauge n (Metric.ediam C.1).toNNReal :=
            ENNReal.tsum_le_tsum fun C => (hs_sub C.2).2.2.2
    · by_cases htop : μ A = ⊤
      · rw [htop]; exact le_top
      let Ann : ℕ → Set (EuclideanSpace ℝ (Fin n)) := fun m =>
        A ∩ { x | (m : ℝ) ≤ ‖x‖ ∧ ‖x‖ < (m : ℝ) + 1 }
      have hAnn_meas : ∀ m, MeasurableSet (Ann m) := fun m =>
        hA.inter ((measurableSet_le measurable_const continuous_norm.measurable).inter
          (measurableSet_lt continuous_norm.measurable measurable_const))
      have hAnn_bdd : ∀ m, Bornology.IsBounded (Ann m) := fun m =>
        (Metric.isBounded_ball (x := (0 : EuclideanSpace ℝ (Fin n))) (r := (m : ℝ) + 1)).subset
          fun x hx => by
            rw [Metric.mem_ball, dist_zero_right]
            exact hx.2.2
      have hAnn_disj : Pairwise (fun m₁ m₂ => Disjoint (Ann m₁) (Ann m₂)) := by
        intro m₁ m₂ hne
        rw [Set.disjoint_left]
        intro x hx₁ hx₂
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · have : (m₁ : ℝ) + 1 ≤ (m₂ : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hlt
          linarith [hx₁.2.2, hx₂.2.1]
        · have : (m₂ : ℝ) + 1 ≤ (m₁ : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hgt
          linarith [hx₂.2.2, hx₁.2.1]
      have hAnn_union : (⋃ m, Ann m) = A := by
        ext x
        simp only [Ann, mem_iUnion, mem_inter_iff]
        constructor
        · rintro ⟨_, hxA, _⟩; exact hxA
        · intro hxA
          exact ⟨Nat.floor ‖x‖, hxA, Nat.floor_le (norm_nonneg x), Nat.lt_floor_add_one ‖x‖⟩
      calc
        hausdorffGauge (cubeGauge n) (cubeFamily μ) A
            = hausdorffGauge (cubeGauge n) (cubeFamily μ) (⋃ m, Ann m) := by rw [hAnn_union]
        _ ≤ ∑' m, hausdorffGauge (cubeGauge n) (cubeFamily μ) (Ann m) :=
            hausdorffGauge_iUnion_le (cubeGauge n) (cubeFamily μ) Ann
        _ ≤ ∑' m, μ (Ann m) := ENNReal.tsum_le_tsum fun m =>
              case_zero_dim_pos_bdd hn μ (Ann m) (hAnn_meas m) (hAnn_bdd m)
                (ne_top_of_le_ne_top htop (measure_mono inter_subset_left))
        _ = μ (⋃ m, Ann m) := (measure_iUnion hAnn_disj hAnn_meas).symm
        _ = μ A := by rw [hAnn_union]

end OMA.P_mo_357981

theorem OMA.solution : type_of% @OMA.S_mo_357981.main := by
  intro n μ hinv
  have hsingle : ∀ x, μ {x} = μ {0} :=
    OMA.P_mo_357981.measure_singleton_eq_zero_pt μ hinv
  set a := μ {0}
  by_cases ha_top : a = ⊤
  · exact OMA.P_mo_357981.case_top μ (fun x => (hsingle x).trans ha_top)
  · by_cases ha_zero : a = 0
    · rcases Nat.eq_zero_or_pos n with rfl | hn
      · exact OMA.P_mo_357981.case_zero_dim_zero μ (fun x => (hsingle x).trans ha_zero)
      · exact OMA.P_mo_357981.case_zero_dim_pos hn μ hinv (fun x => (hsingle x).trans ha_zero)
    · exact OMA.P_mo_357981.case_pos_lt_top μ a (pos_iff_ne_zero.mpr ha_zero) ha_top hsingle
