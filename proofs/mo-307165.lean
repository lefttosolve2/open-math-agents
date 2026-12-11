import OMAStatements.S_mo_307165
import Mathlib.Analysis.Convex.Combination
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

namespace OMA.P_mo_307165

open OMA.S_mo_307165

/-! ### Shared Convex-Hull and Exposed-Face Helpers -/

private lemma polytope_eq_centerMass {d : ℕ} (V : Finset (EuclideanSpace ℝ (Fin d)))
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ polytope V) :
    ∃ (t : Finset (EuclideanSpace ℝ (Fin d))) (w : EuclideanSpace ℝ (Fin d) → ℝ),
      (∀ y ∈ t, 0 ≤ w y) ∧ (∑ y ∈ t, w y = 1) ∧ (↑t ⊆ (V : Set (EuclideanSpace ℝ (Fin d)))) ∧
        t.centerMass w id = x := by
  rw [polytope, convexHull_eq] at hx
  rcases hx with ⟨ι, t, w, z, hw0, hw1, hz, rfl⟩
  classical
  refine ⟨t.image z, fun y => ∑ i ∈ t with z i = y, w i, ?_, ?_, ?_, ?_⟩
  · intro y _
    exact Finset.sum_nonneg fun i hi => hw0 i (Finset.mem_filter.mp hi).1
  · rw [Finset.sum_fiberwise_of_maps_to (fun i hi => Finset.mem_image_of_mem z hi)]
    exact hw1
  · intro y hy
    rcases Finset.mem_image.mp (Finset.mem_coe.mp hy) with ⟨i, hi, rfl⟩
    exact hz i hi
  · rw [Finset.centerMass_eq_of_sum_1 _ _ hw1]
    have hsum1 : ∑ y ∈ t.image z, ∑ i ∈ t with z i = y, w i = 1 := by
      rw [Finset.sum_fiberwise_of_maps_to (fun i hi => Finset.mem_image_of_mem z hi)]
      exact hw1
    rw [Finset.centerMass_eq_of_sum_1 _ _ hsum1]
    rw [← Finset.sum_fiberwise_of_maps_to (g := z) (fun i hi => Finset.mem_image_of_mem z hi)
      (f := fun i => w i • z i)]
    apply Finset.sum_congr rfl
    intro y _
    rw [Finset.sum_smul]
    apply Finset.sum_congr rfl
    intro i hi
    rw [(Finset.mem_filter.mp hi).2, id]

private lemma linear_le_on_polytope {d : ℕ} (V : Finset (EuclideanSpace ℝ (Fin d)))
    (ℓ : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] ℝ) (c : ℝ) (hV : ∀ v ∈ V, ℓ v ≤ c) :
    ∀ x ∈ polytope V, ℓ x ≤ c := by
  intro x hx
  rcases polytope_eq_centerMass V hx with ⟨t, w, hw0, hw1, htV, rfl⟩
  rw [Finset.centerMass_eq_of_sum_1 _ _ hw1, map_sum]
  calc
    ∑ y ∈ t, ℓ (w y • y) = ∑ y ∈ t, w y * ℓ y := by
      apply Finset.sum_congr rfl; intro y _; rw [map_smul, smul_eq_mul]
    _ ≤ ∑ y ∈ t, w y * c := by
      apply Finset.sum_le_sum
      intro y hy
      exact mul_le_mul_of_nonneg_left (hV y (htV hy)) (hw0 y hy)
    _ = (∑ y ∈ t, w y) * c := by rw [← Finset.sum_mul]
    _ = c := by rw [hw1, one_mul]

private lemma exposed_singleton_mem_vertices {d : ℕ} (V : Finset (EuclideanSpace ℝ (Fin d)))
    {v : EuclideanSpace ℝ (Fin d)} (hv : v ∈ V)
    (ℓ : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] ℝ) (hstrict : ∀ w ∈ V, w ≠ v → ℓ w < ℓ v) :
    v ∈ vertices V := by
  refine ⟨subset_convexHull ℝ (V : Set (EuclideanSpace ℝ (Fin d))) (Finset.mem_coe.mpr hv), ?_⟩
  intro x hx y hy hmem
  have hle : ∀ u ∈ V, ℓ u ≤ ℓ v := fun u hu => by
    by_cases huv : u = v
    · subst huv; exact le_rfl
    · exact le_of_lt (hstrict u hu huv)
  have hxle : ℓ x ≤ ℓ v := linear_le_on_polytope V ℓ (ℓ v) hle x hx
  have hyle : ℓ y ≤ ℓ v := linear_le_on_polytope V ℓ (ℓ v) hle y hy
  rcases hmem with ⟨a, b, ha, hb, hab, hcomb⟩
  have hxeq : ℓ x = ℓ v := by
    have hval := congrArg ℓ hcomb
    rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul] at hval
    have h1 : a * (ℓ v - ℓ x) + b * (ℓ v - ℓ y) = 0 := by linear_combination -hval + ℓ v * hab
    have h2 : 0 ≤ b * (ℓ v - ℓ y) := mul_nonneg hb.le (sub_nonneg.mpr hyle)
    have h3 : 0 ≤ a * (ℓ v - ℓ x) := mul_nonneg ha.le (sub_nonneg.mpr hxle)
    have h4 : a * (ℓ v - ℓ x) = 0 := by linarith
    have h5 : ℓ v - ℓ x = 0 := (mul_eq_zero.mp h4).resolve_left ha.ne'
    linarith
  have heq_v : ∀ z ∈ polytope V, ℓ z = ℓ v → z = v := by
    intro z hz hzeq
    rcases polytope_eq_centerMass V hz with ⟨t, w, hw0, hw1, htV, rfl⟩
    rw [Finset.centerMass_eq_of_sum_1 _ _ hw1] at hzeq ⊢
    have hsum0 : ∑ u ∈ t, w u * (ℓ v - ℓ u) = 0 := by
      have h1 : ∑ u ∈ t, w u * ℓ u = ℓ v := by
        rw [map_sum] at hzeq
        simpa [map_smul, smul_eq_mul] using hzeq
      calc
        ∑ u ∈ t, w u * (ℓ v - ℓ u) = (∑ u ∈ t, w u) * ℓ v - ∑ u ∈ t, w u * ℓ u := by
          simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]
        _ = 0 := by rw [hw1, one_mul, h1, sub_self]
    have hzero : ∀ u ∈ t, u ≠ v → w u = 0 := by
      intro u hu huv
      have hnonneg : ∀ y ∈ t, 0 ≤ w y * (ℓ v - ℓ y) := fun y hy =>
        mul_nonneg (hw0 y hy) (sub_nonneg.mpr (hle y (htV hy)))
      have hprod0 : w u * (ℓ v - ℓ u) = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg hnonneg).mp hsum0 u hu
      have hpos : 0 < ℓ v - ℓ u := sub_pos.mpr (hstrict u (htV hu) huv)
      exact (mul_eq_zero.mp hprod0).resolve_right (ne_of_gt hpos)
    have hvt : v ∈ t := by
      by_contra hnv
      have : ∑ u ∈ t, w u = 0 := Finset.sum_eq_zero fun u hu =>
        hzero u hu (fun huv => hnv (huv ▸ hu))
      linarith
    have hwv : w v = 1 := by
      rw [← hw1, Finset.sum_eq_single v]
      · intro u hu huv; exact hzero u hu huv
      · intro hnv; exact absurd hvt hnv
    rw [Finset.sum_eq_single v]
    · simp [hwv]
    · intro u hu huv; simp [hzero u hu huv]
    · intro hnv; exact absurd hvt hnv
  exact heq_v x hx hxeq

private lemma exposed_face_pair {d : ℕ} (V : Finset (EuclideanSpace ℝ (Fin d)))
    {u v : EuclideanSpace ℝ (Fin d)} (hu : u ∈ V) (hv : v ∈ V) (huv : u ≠ v)
    (ℓ : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] ℝ) (c : ℝ)
    (hlu : ℓ u = c) (hlv : ℓ v = c) (hstrict : ∀ w ∈ V, w ≠ u → w ≠ v → ℓ w < c) :
    (∀ x ∈ polytope V, ℓ x ≤ c) ∧ {x ∈ polytope V | ℓ x = c} = segment ℝ u v := by
  have hle : ∀ w ∈ V, ℓ w ≤ c := fun w hw => by
    by_cases hwu : w = u
    · subst hwu; exact le_of_eq hlu
    · by_cases hwv : w = v
      · subst hwv; exact le_of_eq hlv
      · exact le_of_lt (hstrict w hw hwu hwv)
  refine ⟨linear_le_on_polytope V ℓ c hle, ?_⟩
  ext x
  constructor
  · rintro ⟨hx, hxe⟩
    rcases polytope_eq_centerMass V hx with ⟨t, w, hw0, hw1, htV, rfl⟩
    rw [Finset.centerMass_eq_of_sum_1 _ _ hw1] at hxe ⊢
    have hsum0 : ∑ y ∈ t, w y * (c - ℓ y) = 0 := by
      have h1 : ∑ y ∈ t, w y * ℓ y = c := by
        rw [map_sum] at hxe
        simpa [map_smul, smul_eq_mul] using hxe
      calc
        ∑ y ∈ t, w y * (c - ℓ y) = (∑ y ∈ t, w y) * c - ∑ y ∈ t, w y * ℓ y := by
          simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]
        _ = 0 := by rw [hw1, one_mul, h1, sub_self]
    have hzero : ∀ y ∈ t, y ≠ u → y ≠ v → w y = 0 := by
      intro y hy hyu hyv
      have hnonneg : ∀ z ∈ t, 0 ≤ w z * (c - ℓ z) := fun z hz =>
        mul_nonneg (hw0 z hz) (sub_nonneg.mpr (hle z (htV hz)))
      have hprod0 : w y * (c - ℓ y) = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg hnonneg).mp hsum0 y hy
      have hpos : 0 < c - ℓ y := sub_pos.mpr (hstrict y (htV hy) hyu hyv)
      exact (mul_eq_zero.mp hprod0).resolve_right (ne_of_gt hpos)
    let a : ℝ := if u ∈ t then w u else 0
    let b : ℝ := if v ∈ t then w v else 0
    have ha : 0 ≤ a := by dsimp [a]; split_ifs with h; exact hw0 u h; exact le_rfl
    have hb : 0 ≤ b := by dsimp [b]; split_ifs with h; exact hw0 v h; exact le_rfl
    have hab : a + b = 1 := by
      rw [← hw1]
      have hsub : ∑ y ∈ t, w y = ∑ y ∈ t ∩ ({u, v} : Finset _), w y := by
        rw [Finset.sum_subset Finset.inter_subset_left]
        intro y hy hyn
        simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton, not_and,
          not_or] at hyn
        exact hzero y hy (hyn hy).1 (hyn hy).2
      rw [hsub]
      by_cases hut : u ∈ t <;> by_cases hvt : v ∈ t
      · have : t ∩ {u, v} = {u, v} := by
          ext y; simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
          constructor
          · exact fun h => h.2
          · rintro (rfl | rfl) <;> simp [hut, hvt]
        rw [this, Finset.sum_pair huv]; simp [a, b, hut, hvt]
      · have : t ∩ {u, v} = {u} := by
          ext y; simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
          constructor
          · rintro ⟨hy, rfl | rfl⟩
            · rfl
            · exact absurd hy hvt
          · rintro rfl; exact ⟨hut, Or.inl rfl⟩
        rw [this, Finset.sum_singleton]; simp [a, b, hut, hvt]
      · have : t ∩ {u, v} = {v} := by
          ext y; simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
          constructor
          · rintro ⟨hy, rfl | rfl⟩
            · exact absurd hy hut
            · rfl
          · rintro rfl; exact ⟨hvt, Or.inr rfl⟩
        rw [this, Finset.sum_singleton]; simp [a, b, hut, hvt]
      · have : t ∩ {u, v} = ∅ := by
          ext y; simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton,
            Finset.notMem_empty, iff_false, not_and, not_or]
          intro hy; exact ⟨fun h => hut (h ▸ hy), fun h => hvt (h ▸ hy)⟩
        rw [this, Finset.sum_empty] at hsub
        rw [hsub] at hw1
        exact absurd hw1 zero_ne_one
    have hcomb : a • u + b • v = ∑ y ∈ t, w y • id y := by
      have hsub : ∑ y ∈ t, w y • id y = ∑ y ∈ t ∩ ({u, v} : Finset _), w y • y := by
        change ∑ y ∈ t, w y • y = ∑ y ∈ t ∩ ({u, v} : Finset _), w y • y
        rw [Finset.sum_subset Finset.inter_subset_left]
        intro y hy hyn
        simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton, not_and,
          not_or] at hyn
        simp [hzero y hy (hyn hy).1 (hyn hy).2]
      rw [hsub]
      by_cases hut : u ∈ t <;> by_cases hvt : v ∈ t
      · have : t ∩ {u, v} = {u, v} := by
          ext y; simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
          constructor
          · exact fun h => h.2
          · rintro (rfl | rfl) <;> simp [hut, hvt]
        rw [this, Finset.sum_pair huv]; simp [a, b, hut, hvt]
      · have : t ∩ {u, v} = {u} := by
          ext y; simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
          constructor
          · rintro ⟨hy, rfl | rfl⟩
            · rfl
            · exact absurd hy hvt
          · rintro rfl; exact ⟨hut, Or.inl rfl⟩
        rw [this, Finset.sum_singleton]; simp [a, b, hut, hvt]
      · have : t ∩ {u, v} = {v} := by
          ext y; simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
          constructor
          · rintro ⟨hy, rfl | rfl⟩
            · exact absurd hy hut
            · rfl
          · rintro rfl; exact ⟨hvt, Or.inr rfl⟩
        rw [this, Finset.sum_singleton]; simp [a, b, hut, hvt]
      · exfalso
        simp [a, b, hut, hvt] at hab
    exact ⟨a, b, ha, hb, hab, hcomb⟩
  · rintro ⟨a, b, ha, hb, hab, rfl⟩
    refine ⟨?_, ?_⟩
    · exact (convex_convexHull ℝ (V : Set (EuclideanSpace ℝ (Fin d)))) (subset_convexHull ℝ (V : Set (EuclideanSpace ℝ (Fin d))) (Finset.mem_coe.mpr hu)) (subset_convexHull ℝ (V : Set (EuclideanSpace ℝ (Fin d))) (Finset.mem_coe.mpr hv))
        ha hb hab
    · rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul, hlu, hlv, ← add_mul, hab, one_mul]

private lemma linearIsometryEquiv_maps_polytope {d : ℕ}
    (V : Finset (EuclideanSpace ℝ (Fin d)))
    (e : EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d))
    (hV : e '' (V : Set (EuclideanSpace ℝ (Fin d))) = (V : Set (EuclideanSpace ℝ (Fin d)))) :
    e.toIsometryEquiv '' polytope V = polytope V := by
  change e.toLinearMap '' convexHull ℝ (V : Set _) = convexHull ℝ (V : Set _)
  rw [LinearMap.image_convexHull]
  exact congrArg (convexHull ℝ) hV

private lemma isFullDim_of_vectorSpan_eq_top {d : ℕ}
    (V : Finset (EuclideanSpace ℝ (Fin d))) (hVne : V.Nonempty)
    (hspan : vectorSpan ℝ (V : Set (EuclideanSpace ℝ (Fin d))) = ⊤) :
    IsFullDim V := by
  rcases hVne with ⟨p, hp⟩
  rw [IsFullDim, eq_top_iff]
  intro x _
  have hmem : x -ᵥ p ∈ vectorSpan ℝ (V : Set (EuclideanSpace ℝ (Fin d))) := by rw [hspan]; trivial
  have hdir : x -ᵥ p ∈ (affineSpan ℝ (V : Set (EuclideanSpace ℝ (Fin d)))).direction := by
    rwa [direction_affineSpan]
  have hp_mem : p ∈ affineSpan ℝ (V : Set (EuclideanSpace ℝ (Fin d))) :=
    subset_affineSpan ℝ (V : Set (EuclideanSpace ℝ (Fin d))) (Finset.mem_coe.mpr hp)
  have := AffineSubspace.vadd_mem_of_mem_direction hdir hp_mem
  rwa [vsub_vadd] at this

/-! ### Part 1: Hypersimplices `Δ(d + 1, k)` for all `d ≥ 2` -/

private abbrev E1 (d : ℕ) := EuclideanSpace ℝ (Fin (d + 1))

private def sumCoord (d : ℕ) : E1 d →ₗ[ℝ] ℝ where
  toFun x := ∑ j : Fin (d + 1), x j
  map_add' x y := by simp [Finset.sum_add_distrib]
  map_smul' r x := by simp [← Finset.mul_sum]

private def sumZeroSubspace (d : ℕ) : Submodule ℝ (E1 d) :=
  LinearMap.ker (sumCoord d)

private lemma mem_sumZeroSubspace {d : ℕ} {x : E1 d} :
    x ∈ sumZeroSubspace d ↔ ∑ j : Fin (d + 1), x j = 0 := Iff.rfl

private lemma finrank_sumZeroSubspace (d : ℕ) :
    Module.finrank ℝ (sumZeroSubspace d) = d := by
  have hsurj : LinearMap.range (sumCoord d) = ⊤ := by
    rw [eq_top_iff]
    intro r _
    refine ⟨EuclideanSpace.single (0 : Fin (d + 1)) r, ?_⟩
    simp [sumCoord]
  have hrk := LinearMap.finrank_range_add_finrank_ker (sumCoord d)
  rw [hsurj, finrank_top, Module.finrank_self] at hrk
  have hdim : Module.finrank ℝ (E1 d) = d + 1 := by
    simp [E1]
  rw [hdim] at hrk
  change Module.finrank ℝ (LinearMap.ker (sumCoord d)) = d
  omega

private noncomputable def isoSumZero (d : ℕ) :
    sumZeroSubspace d ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d) :=
  ((stdOrthonormalBasis ℝ (sumZeroSubspace d)).reindex (finCongr (finrank_sumZeroSubspace d))).repr

private noncomputable def hPt (d k : ℕ) (S : Finset (Fin (d + 1))) (hS : S.card = k) :
    sumZeroSubspace d :=
  ⟨WithLp.equiv 2 (Fin (d + 1) → ℝ) |>.symm
      (fun j => (if j ∈ S then (1 : ℝ) else 0) - (k : ℝ) / ((d + 1 : ℕ) : ℝ)), by
    rw [mem_sumZeroSubspace]
    change ∑ j : Fin (d + 1), ((if j ∈ S then (1 : ℝ) else 0) - (k : ℝ) / ((d + 1 : ℕ) : ℝ)) = 0
    rw [Finset.sum_sub_distrib, Finset.sum_boole, Finset.filter_mem_eq_inter, Finset.univ_inter,
      hS, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hd : ((d + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    field_simp [hd]
    ring⟩

private lemma hPt_apply (d k : ℕ) (S : Finset (Fin (d + 1))) (hS : S.card = k) (j : Fin (d + 1)) :
    ((hPt d k S hS : E1 d) j) = (if j ∈ S then (1 : ℝ) else 0) - (k : ℝ) / ((d + 1 : ℕ) : ℝ) :=
  rfl

private lemma hPt_injective (d k : ℕ) {S T : Finset (Fin (d + 1))} (hS : S.card = k)
    (hT : T.card = k) (h : hPt d k S hS = hPt d k T hT) : S = T := by
  ext j
  have hj := congrArg (fun x : sumZeroSubspace d => (x : E1 d) j) h
  simp only [hPt_apply, sub_left_inj] at hj
  by_cases h1 : j ∈ S <;> by_cases h2 : j ∈ T <;> simp [h1, h2] at hj ⊢

private noncomputable def hyperV (d k : ℕ) : Finset (EuclideanSpace ℝ (Fin d)) :=
  (Finset.powersetCard k (Finset.univ : Finset (Fin (d + 1)))).attach.image
    (fun S => isoSumZero d (hPt d k S.1 (Finset.mem_powersetCard.mp S.2).2))

private lemma mem_hyperV_iff (d k : ℕ) (x : EuclideanSpace ℝ (Fin d)) :
    x ∈ hyperV d k ↔ ∃ (S : Finset (Fin (d + 1))) (hS : S.card = k),
      x = isoSumZero d (hPt d k S hS) := by
  simp only [hyperV, Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists,
    Finset.mem_powersetCard, Finset.subset_univ, true_and]
  constructor
  · rintro ⟨S, hS, rfl⟩; exact ⟨S, hS, rfl⟩
  · rintro ⟨S, hS, rfl⟩; exact ⟨S, hS, rfl⟩

private lemma hyperV_vertices (d k : ℕ) :
    vertices (hyperV d k) = (hyperV d k : Set (EuclideanSpace ℝ (Fin d))) := by
  apply Set.Subset.antisymm extremePoints_convexHull_subset
  intro x hx
  rcases (mem_hyperV_iff d k x).mp hx with ⟨S, hS, rfl⟩
  let ℓ0 : sumZeroSubspace d →ₗ[ℝ] ℝ :=
    { toFun := fun v => ∑ j ∈ S, (v : E1 d) j
      map_add' := fun u v => by simp [Finset.sum_add_distrib]
      map_smul' := fun r u => by simp [← Finset.mul_sum] }
  let ℓ : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] ℝ := ℓ0.comp (isoSumZero d).symm.toLinearMap
  have hval : ∀ (T : Finset (Fin (d + 1))) (hT : T.card = k),
      ℓ (isoSumZero d (hPt d k T hT)) =
        ((S ∩ T).card : ℝ) - (k : ℝ) * ((k : ℝ) / ((d + 1 : ℕ) : ℝ)) := by
    intro T hT
    change ℓ0 ((isoSumZero d).symm (isoSumZero d (hPt d k T hT))) = _
    rw [LinearIsometryEquiv.symm_apply_apply]
    simp only [ℓ0, LinearMap.coe_mk, AddHom.coe_mk, hPt_apply]
    rw [Finset.sum_sub_distrib, Finset.sum_boole, Finset.filter_mem_eq_inter, Finset.sum_const, hS, nsmul_eq_mul]
  apply exposed_singleton_mem_vertices (hyperV d k) hx ℓ
  intro w hw hne
  rcases (mem_hyperV_iff d k w).mp hw with ⟨T, hT, rfl⟩
  rw [hval T hT, hval S hS, Finset.inter_self, hS]
  have hST : S ≠ T := fun h => hne (by subst h; rfl)
  have hlt : (S ∩ T).card < k := by
    have hle : (S ∩ T).card ≤ S.card := Finset.card_le_card Finset.inter_subset_left
    have hne_card : (S ∩ T).card ≠ S.card := by
      intro heq
      have hsub : S ⊆ T := by
        have := Finset.eq_of_subset_of_card_le Finset.inter_subset_left (le_of_eq heq.symm)
        rw [← this]; exact Finset.inter_subset_right
      exact hST (Finset.eq_of_subset_of_card_le hsub (by omega))
    omega
  have hltR : ((S ∩ T).card : ℝ) < (k : ℝ) := by exact_mod_cast hlt
  linarith

private lemma hyperV_ncard (d k : ℕ) :
    (vertices (hyperV d k)).ncard = (d + 1).choose k := by
  rw [hyperV_vertices d k, Set.ncard_coe_finset]
  rw [hyperV, Finset.card_image_of_injective]
  · rw [Finset.card_attach, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
  · intro a b hab
    apply Subtype.ext
    exact hPt_injective d k (Finset.mem_powersetCard.mp a.2).2
      (Finset.mem_powersetCard.mp b.2).2 ((isoSumZero d).injective hab)

private lemma hyperV_isFullDim (d k : ℕ) (hk1 : 1 ≤ k) (hkd : k ≤ d) :
    IsFullDim (hyperV d k) := by
  let S0 : Finset (Fin (d + 1)) := Finset.univ.filter (fun j : Fin (d + 1) => j.val < k)
  have hS0 : S0.card = k := by
    have hbij : S0 = (Finset.univ : Finset (Fin k)).map
        ⟨fun i : Fin k => (⟨i.val, by omega⟩ : Fin (d + 1)), fun a b h =>
          Fin.ext (by simpa using congrArg Fin.val h)⟩ := by
      ext j
      simp only [S0, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map]
      constructor
      · intro hj; exact ⟨⟨j.val, hj⟩, rfl⟩
      · rintro ⟨i, rfl⟩; exact i.isLt
    rw [hbij, Finset.card_map, Finset.card_univ, Fintype.card_fin]
  have hne : (hyperV d k).Nonempty := ⟨isoSumZero d (hPt d k S0 hS0),
    (mem_hyperV_iff d k _).mpr ⟨S0, hS0, rfl⟩⟩
  apply isFullDim_of_vectorSpan_eq_top _ hne
  rw [eq_top_iff]
  intro y _
  let x : sumZeroSubspace d := (isoSumZero d).symm y
  have hy : y = isoSumZero d x := ((isoSumZero d).apply_symm_apply y).symm
  rw [hy]
  let a : Fin (d + 1) := ⟨0, by omega⟩
  let b : Fin (d + 1) := ⟨k, by omega⟩
  have ha : a ∈ S0 := by simp [S0, a]; omega
  have hb : b ∉ S0 := by simp [S0, b]
  let diffVec : Fin (d + 1) → sumZeroSubspace d := fun j =>
    ⟨WithLp.equiv 2 (Fin (d + 1) → ℝ) |>.symm
      (fun r => (if r = j then (1 : ℝ) else 0) - (if r = a then (1 : ℝ) else 0)), by
      rw [mem_sumZeroSubspace]
      change ∑ r : Fin (d + 1), ((if r = j then (1 : ℝ) else 0) - (if r = a then (1 : ℝ) else 0)) = 0
      simp [Finset.sum_sub_distrib]⟩
  have hdiff_mem : ∀ j : Fin (d + 1), isoSumZero d (diffVec j) ∈ vectorSpan ℝ (hyperV d k : Set (EuclideanSpace ℝ (Fin d))) := by
    intro j
    by_cases hj : j ∈ S0
    · by_cases hja : j = a
      · subst hja
        have hz : diffVec a = 0 := by
          apply Subtype.ext; ext r; simp [diffVec]
        rw [hz, map_zero]
        exact Submodule.zero_mem _
      · let T1 : Finset (Fin (d + 1)) := insert b (S0.erase a)
        have hT1 : T1.card = k := by
          rw [Finset.card_insert_of_notMem, Finset.card_erase_of_mem ha, hS0]; omega
          intro hmem; exact hb (Finset.mem_of_mem_erase hmem)
        let T2 : Finset (Fin (d + 1)) := insert b (S0.erase j)
        have hT2 : T2.card = k := by
          rw [Finset.card_insert_of_notMem, Finset.card_erase_of_mem hj, hS0]; omega
          intro hmem; exact hb (Finset.mem_of_mem_erase hmem)
        have heq : diffVec j = (hPt d k T1 hT1 - hPt d k S0 hS0) - (hPt d k T2 hT2 - hPt d k S0 hS0) := by
          apply Subtype.ext; ext r
          change (if r = j then (1 : ℝ) else 0) - (if r = a then (1 : ℝ) else 0) =
            ((hPt d k T1 hT1 : E1 d) r - (hPt d k S0 hS0 : E1 d) r) -
            ((hPt d k T2 hT2 : E1 d) r - (hPt d k S0 hS0 : E1 d) r)
          simp only [hPt_apply, T1, T2, Finset.mem_insert, Finset.mem_erase]
          by_cases hrb : r = b
          · subst hrb; have hba : b ≠ a := fun h => hb (h ▸ ha)
            have hbj : b ≠ j := fun h => hb (h ▸ hj)
            simp [hba, hbj, hb]
          · by_cases hra : r = a
            · subst hra; simp [hrb, Ne.symm hja, ha]; ring
            · by_cases hrj : r = j
              · subst hrj; simp [hrb, hra, hj]
              · by_cases hrs : r ∈ S0 <;> simp [hrb, hra, hrj, hrs]
        rw [heq, map_sub, map_sub, map_sub]
        have hm1 : isoSumZero d (hPt d k T1 hT1) - isoSumZero d (hPt d k S0 hS0) ∈
            vectorSpan ℝ (hyperV d k : Set (EuclideanSpace ℝ (Fin d))) :=
          vsub_mem_vectorSpan ℝ (Finset.mem_coe.mpr ((mem_hyperV_iff d k _).mpr ⟨T1, hT1, rfl⟩))
            (Finset.mem_coe.mpr ((mem_hyperV_iff d k _).mpr ⟨S0, hS0, rfl⟩))
        have hm2 : isoSumZero d (hPt d k T2 hT2) - isoSumZero d (hPt d k S0 hS0) ∈
            vectorSpan ℝ (hyperV d k : Set (EuclideanSpace ℝ (Fin d))) :=
          vsub_mem_vectorSpan ℝ (Finset.mem_coe.mpr ((mem_hyperV_iff d k _).mpr ⟨T2, hT2, rfl⟩))
            (Finset.mem_coe.mpr ((mem_hyperV_iff d k _).mpr ⟨S0, hS0, rfl⟩))
        exact Submodule.sub_mem _ hm1 hm2
    · let T : Finset (Fin (d + 1)) := insert j (S0.erase a)
      have hT : T.card = k := by
        rw [Finset.card_insert_of_notMem, Finset.card_erase_of_mem ha, hS0]; omega
        intro hmem; exact hj (Finset.mem_of_mem_erase hmem)
      have heq : diffVec j = hPt d k T hT - hPt d k S0 hS0 := by
        apply Subtype.ext; ext r
        change (if r = j then (1 : ℝ) else 0) - (if r = a then (1 : ℝ) else 0) =
          (hPt d k T hT : E1 d) r - (hPt d k S0 hS0 : E1 d) r
        simp only [hPt_apply, T, Finset.mem_insert, Finset.mem_erase]
        by_cases hrj : r = j
        · subst hrj; have hra : r ≠ a := fun h => hj (h ▸ ha)
          simp [hra, hj]
        · by_cases hra : r = a
          · subst hra; simp [hrj, ha]; ring
          · by_cases hrs : r ∈ S0 <;> simp [hrj, hra, hrs]
      rw [heq, map_sub]
      exact vsub_mem_vectorSpan ℝ (Finset.mem_coe.mpr ((mem_hyperV_iff d k _).mpr ⟨T, hT, rfl⟩))
        (Finset.mem_coe.mpr ((mem_hyperV_iff d k _).mpr ⟨S0, hS0, rfl⟩))
  have hx_eq : x = ∑ j : Fin (d + 1), (x : E1 d) j • diffVec j := by
    apply Subtype.ext; ext r
    have hsum0 : ∑ j : Fin (d + 1), (x : E1 d) j = 0 := x.2
    have hsum_apply : ∀ (s : Finset (Fin (d + 1))) (g : Fin (d + 1) → E1 d),
        (∑ j ∈ s, g j) r = ∑ j ∈ s, g j r := fun s g => by
      induction s using Finset.cons_induction with
      | empty => rfl
      | cons u t hu ih => simp
    rw [Submodule.coe_sum]
    change (x : E1 d) r = (∑ j : Fin (d + 1), ((x : E1 d) j • diffVec j : E1 d)) r
    rw [hsum_apply]
    have hterm : ∀ j : Fin (d + 1), ((x : E1 d) j • diffVec j : E1 d) r =
        (x : E1 d) j * ((if r = j then (1 : ℝ) else 0) - (if r = a then (1 : ℝ) else 0)) := fun j => rfl
    simp_rw [hterm]
    simp only [mul_sub, Finset.sum_sub_distrib, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    by_cases hra : r = a
    · simp [hra, hsum0]
    · simp [hra]
  rw [hx_eq, map_sum]
  exact Submodule.sum_mem _ fun j _ => by
    rw [map_smul]
    exact Submodule.smul_mem _ _ (hdiff_mem j)

private lemma hyperV_isEdge_iff (d k : ℕ) (hk1 : 1 ≤ k) {S T : Finset (Fin (d + 1))}
    (hS : S.card = k) (hT : T.card = k) :
    IsEdge (hyperV d k) (isoSumZero d (hPt d k S hS)) (isoSumZero d (hPt d k T hT)) ↔
      (S ∩ T).card = k - 1 := by
  constructor
  · rintro ⟨hne, _, _, ℓ, c, hle, hface⟩
    have hST : S ≠ T := fun h => hne (by subst h; rfl)
    have hlt_k : (S ∩ T).card < k := by
      have h1 : (S ∩ T).card ≤ S.card := Finset.card_le_card Finset.inter_subset_left
      have h2 : (S ∩ T).card ≠ S.card := by
        intro heq
        have hsub : S ⊆ T := by
          have := Finset.eq_of_subset_of_card_le Finset.inter_subset_left (le_of_eq heq.symm)
          rw [← this]; exact Finset.inter_subset_right
        exact hST (Finset.eq_of_subset_of_card_le hsub (by omega))
      omega
    by_contra hne_k1
    have hle_k2 : (S ∩ T).card ≤ k - 2 := by omega
    have hcard_sdiff1 : 2 ≤ (S \ T).card := by
      have := Finset.card_sdiff_add_card_inter S T; omega
    have hcard_sdiff2 : 2 ≤ (T \ S).card := by
      have := Finset.card_sdiff_add_card_inter T S
      rw [Finset.inter_comm] at this; omega
    rcases Finset.one_lt_card.mp (by omega : 1 < (S \ T).card) with ⟨a₁, ha₁, a₂, ha₂, ha12⟩
    rcases Finset.card_pos.mp (by omega : 0 < (T \ S).card) with ⟨b, hb⟩
    have ha₁S : a₁ ∈ S := (Finset.mem_sdiff.mp ha₁).1
    have ha₁T : a₁ ∉ T := (Finset.mem_sdiff.mp ha₁).2
    have ha₂S : a₂ ∈ S := (Finset.mem_sdiff.mp ha₂).1
    have ha₂T : a₂ ∉ T := (Finset.mem_sdiff.mp ha₂).2
    have hbT : b ∈ T := (Finset.mem_sdiff.mp hb).1
    have hbS : b ∉ S := (Finset.mem_sdiff.mp hb).2
    let S' : Finset (Fin (d + 1)) := insert b (S.erase a₁)
    let T' : Finset (Fin (d + 1)) := insert a₁ (T.erase b)
    have hS' : S'.card = k := by
      rw [Finset.card_insert_of_notMem, Finset.card_erase_of_mem ha₁S, hS]; omega
      intro hmem; exact hbS (Finset.mem_of_mem_erase hmem)
    have hT' : T'.card = k := by
      rw [Finset.card_insert_of_notMem, Finset.card_erase_of_mem hbT, hT]; omega
      intro hmem; exact ha₁T (Finset.mem_of_mem_erase hmem)
    have hsum_eq : hPt d k S' hS' + hPt d k T' hT' = hPt d k S hS + hPt d k T hT := by
      apply Subtype.ext; ext j
      change (hPt d k S' hS' : E1 d) j + (hPt d k T' hT' : E1 d) j =
        (hPt d k S hS : E1 d) j + (hPt d k T hT : E1 d) j
      simp only [hPt_apply, S', T', Finset.mem_insert, Finset.mem_erase]
      by_cases hja : j = a₁
      · subst hja; have hab : j ≠ b := fun h => hbS (h ▸ ha₁S)
        simp [hab, ha₁S, ha₁T]; ring
      · by_cases hjb : j = b
        · subst hjb; simp [hja, hbS, hbT]; ring
        · by_cases hjS : j ∈ S <;> by_cases hjT : j ∈ T <;> simp [hja, hjb, hjS, hjT]
    have hlu : ℓ (isoSumZero d (hPt d k S hS)) = c := by
      have hmem : isoSumZero d (hPt d k S hS) ∈ segment ℝ (isoSumZero d (hPt d k S hS))
          (isoSumZero d (hPt d k T hT)) := left_mem_segment ℝ _ _
      rw [← hface] at hmem; exact hmem.2
    have hlv : ℓ (isoSumZero d (hPt d k T hT)) = c := by
      have hmem : isoSumZero d (hPt d k T hT) ∈ segment ℝ (isoSumZero d (hPt d k S hS))
          (isoSumZero d (hPt d k T hT)) := right_mem_segment ℝ _ _
      rw [← hface] at hmem; exact hmem.2
    have hS'mem : isoSumZero d (hPt d k S' hS') ∈ polytope (hyperV d k) :=
      subset_convexHull ℝ _ ((mem_hyperV_iff d k _).mpr ⟨S', hS', rfl⟩)
    have hT'mem : isoSumZero d (hPt d k T' hT') ∈ polytope (hyperV d k) :=
      subset_convexHull ℝ _ ((mem_hyperV_iff d k _).mpr ⟨T', hT', rfl⟩)
    have hleS' : ℓ (isoSumZero d (hPt d k S' hS')) ≤ c := hle _ hS'mem
    have hleT' : ℓ (isoSumZero d (hPt d k T' hT')) ≤ c := hle _ hT'mem
    have hsum_l : ℓ (isoSumZero d (hPt d k S' hS')) + ℓ (isoSumZero d (hPt d k T' hT')) = c + c := by
      rw [← map_add, ← map_add, hsum_eq, map_add, map_add, hlu, hlv]
    have hlS' : ℓ (isoSumZero d (hPt d k S' hS')) = c := by linarith
    have hseg : isoSumZero d (hPt d k S' hS') ∈ segment ℝ (isoSumZero d (hPt d k S hS))
        (isoSumZero d (hPt d k T hT)) := by
      rw [← hface]; exact ⟨hS'mem, hlS'⟩
    rcases hseg with ⟨u, v, hu0, hv0, huv1, hcomb⟩
    have hpt_comb : u • hPt d k S hS + v • hPt d k T hT = hPt d k S' hS' := by
      apply (isoSumZero d).injective
      rw [map_add, map_smul, map_smul, hcomb]
    have hb_eq := congrArg (fun z : sumZeroSubspace d => (z : E1 d) b) hpt_comb
    have ha2_eq := congrArg (fun z : sumZeroSubspace d => (z : E1 d) a₂) hpt_comb
    have hbS' : b ∈ S' := Finset.mem_insert_self b _
    have ha2S' : a₂ ∈ S' := Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨Ne.symm ha12, ha₂S⟩)
    change u * (hPt d k S hS : E1 d) b + v * (hPt d k T hT : E1 d) b = (hPt d k S' hS' : E1 d) b at hb_eq
    change u * (hPt d k S hS : E1 d) a₂ + v * (hPt d k T hT : E1 d) a₂ = (hPt d k S' hS' : E1 d) a₂ at ha2_eq
    simp only [hPt_apply, hbS, hbT, hbS', ha₂S, ha₂T, ha2S', ↓reduceIte] at hb_eq ha2_eq
    have hv1 : v = 1 := by linear_combination hb_eq + ((k : ℝ) / ((d + 1 : ℕ) : ℝ)) * huv1
    have hu0' : u = 0 := by linarith
    rw [hu0', hv1] at ha2_eq; linarith
  · intro hinter
    have hST : S ≠ T := by
      intro h; subst h; rw [Finset.inter_self, hS] at hinter; omega
    have hne : isoSumZero d (hPt d k S hS) ≠ isoSumZero d (hPt d k T hT) := fun h =>
      hST (hPt_injective d k hS hT ((isoSumZero d).injective h))
    have hSm : isoSumZero d (hPt d k S hS) ∈ hyperV d k := (mem_hyperV_iff d k _).mpr ⟨S, hS, rfl⟩
    have hTm : isoSumZero d (hPt d k T hT) ∈ hyperV d k := (mem_hyperV_iff d k _).mpr ⟨T, hT, rfl⟩
    refine ⟨hne, by rw [hyperV_vertices]; exact hSm, by rw [hyperV_vertices]; exact hTm, ?_⟩
    let ℓ0 : sumZeroSubspace d →ₗ[ℝ] ℝ :=
      { toFun := fun v => (∑ j ∈ S ∩ T, (v : E1 d) j) + (∑ j ∈ S ∪ T, (v : E1 d) j)
        map_add' := fun u v => by simp [Finset.sum_add_distrib]; ring
        map_smul' := fun r u => by simp only [Submodule.coe_smul, PiLp.smul_apply, smul_eq_mul, ← Finset.mul_sum, mul_add]; rfl }
    let ℓ : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] ℝ := ℓ0.comp (isoSumZero d).symm.toLinearMap
    let c : ℝ := ((k - 1 : ℕ) : ℝ) + (k : ℝ) -
      (((S ∩ T).card : ℝ) + ((S ∪ T).card : ℝ)) * ((k : ℝ) / ((d + 1 : ℕ) : ℝ))
    have hval : ∀ (U : Finset (Fin (d + 1))) (hU : U.card = k),
        ℓ (isoSumZero d (hPt d k U hU)) =
          ((U ∩ (S ∩ T)).card : ℝ) + ((U ∩ (S ∪ T)).card : ℝ) -
          (((S ∩ T).card : ℝ) + ((S ∪ T).card : ℝ)) * ((k : ℝ) / ((d + 1 : ℕ) : ℝ)) := by
      intro U hU
      change ℓ0 ((isoSumZero d).symm (isoSumZero d (hPt d k U hU))) = _
      rw [LinearIsometryEquiv.symm_apply_apply]
      simp only [ℓ0, LinearMap.coe_mk, AddHom.coe_mk, hPt_apply]
      rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, Finset.sum_boole, Finset.sum_boole,
        Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul]
      have h1 : (Finset.filter (fun x => x ∈ U) (S ∩ T)) = U ∩ (S ∩ T) := by
        ext j; simp [Finset.mem_filter, Finset.mem_inter, and_comm]
      have h2 : (Finset.filter (fun x => x ∈ U) (S ∪ T)) = U ∩ (S ∪ T) := by
        ext j; simp [Finset.mem_filter, Finset.mem_inter, and_comm]
      rw [h1, h2]
      ring
    have hlu : ℓ (isoSumZero d (hPt d k S hS)) = c := by
      rw [hval S hS]
      have h1 : S ∩ (S ∩ T) = S ∩ T := by ext j; simp
      have h2 : S ∩ (S ∪ T) = S := by ext j; simp; tauto
      rw [h1, h2, hS]; dsimp only [c]; rw [hinter]
    have hlv : ℓ (isoSumZero d (hPt d k T hT)) = c := by
      rw [hval T hT]
      have h1 : T ∩ (S ∩ T) = S ∩ T := by ext j; simp
      have h2 : T ∩ (S ∪ T) = T := by ext j; simp
      rw [h1, h2, hT]; dsimp only [c]; rw [hinter]
    refine ⟨ℓ, c, exposed_face_pair (hyperV d k) hSm hTm hne ℓ c hlu hlv ?_⟩
    intro w hw hwu hwv
    rcases (mem_hyperV_iff d k w).mp hw with ⟨U, hU, rfl⟩
    rw [hval U hU]
    have hUS : U ≠ S := fun h => hwu (by subst h; rfl)
    have hUT : U ≠ T := fun h => hwv (by subst h; rfl)
    have hc1 : (U ∩ (S ∩ T)).card ≤ k - 1 := by
      rw [← hinter]; exact Finset.card_le_card Finset.inter_subset_right
    have hc2 : (U ∩ (S ∪ T)).card ≤ k := by
      rw [← hU]; exact Finset.card_le_card Finset.inter_subset_left
    have hstrict_nat : (U ∩ (S ∩ T)).card + (U ∩ (S ∪ T)).card < (k - 1) + k := by
      by_contra hge
      have heq1 : (U ∩ (S ∩ T)).card = (S ∩ T).card := by omega
      have heq2 : (U ∩ (S ∪ T)).card = U.card := by omega
      have hsub1 : S ∩ T ⊆ U := by
        have := Finset.eq_of_subset_of_card_le Finset.inter_subset_right (le_of_eq heq1.symm)
        rw [← this]; exact Finset.inter_subset_left
      have hsub2 : U ⊆ S ∪ T := by
        have := Finset.eq_of_subset_of_card_le Finset.inter_subset_left (le_of_eq heq2.symm)
        rw [← this]; exact Finset.inter_subset_right
      have hcard_union : (S ∪ T).card = k + 1 := by
        have := Finset.card_union_add_card_inter S T; omega
      have hcard_sdiff_S : (S \ (S ∩ T)).card = 1 := by
        have := Finset.card_sdiff_add_card_inter S T
        rw [show S \ (S ∩ T) = S \ T by ext j; simp]; omega
      have hcard_sdiff_T : (T \ (S ∩ T)).card = 1 := by
        have := Finset.card_sdiff_add_card_inter T S
        rw [Finset.inter_comm] at this
        rw [show T \ (S ∩ T) = T \ S by ext j; simp]; omega
      rcases Finset.card_eq_one.mp hcard_sdiff_S with ⟨a, ha⟩
      rcases Finset.card_eq_one.mp hcard_sdiff_T with ⟨b, hb⟩
      have hcard_Udiff : (U \ (S ∩ T)).card = 1 := by
        have := Finset.card_sdiff_add_card_inter U (S ∩ T)
        rw [Finset.inter_eq_right.mpr hsub1] at this; omega
      rcases Finset.card_eq_one.mp hcard_Udiff with ⟨x, hx⟩
      have hxU : x ∈ U := (Finset.mem_sdiff.mp (hx ▸ Finset.mem_singleton_self x)).1
      have hxST : x ∉ S ∩ T := (Finset.mem_sdiff.mp (hx ▸ Finset.mem_singleton_self x)).2
      have hx_or : x ∈ S ∨ x ∈ T := Finset.mem_union.mp (hsub2 hxU)
      rcases hx_or with hxS | hxT
      · have hxa : x = a := Finset.mem_singleton.mp (ha ▸ Finset.mem_sdiff.mpr ⟨hxS, hxST⟩)
        apply hUS
        ext j
        by_cases hj : j ∈ S ∩ T
        · exact ⟨fun _ => (Finset.mem_inter.mp hj).1, fun _ => hsub1 hj⟩
        · constructor
          · intro hjU
            have : j = x := Finset.mem_singleton.mp (hx ▸ Finset.mem_sdiff.mpr ⟨hjU, hj⟩)
            rw [this]; exact hxS
          · intro hjS
            have : j = a := Finset.mem_singleton.mp (ha ▸ Finset.mem_sdiff.mpr ⟨hjS, hj⟩)
            rw [this, ← hxa]; exact hxU
      · have hxb : x = b := Finset.mem_singleton.mp (hb ▸ Finset.mem_sdiff.mpr ⟨hxT, hxST⟩)
        apply hUT
        ext j
        by_cases hj : j ∈ S ∩ T
        · exact ⟨fun _ => (Finset.mem_inter.mp hj).2, fun _ => hsub1 hj⟩
        · constructor
          · intro hjU
            have : j = x := Finset.mem_singleton.mp (hx ▸ Finset.mem_sdiff.mpr ⟨hjU, hj⟩)
            rw [this]; exact hxT
          · intro hjT
            have : j = b := Finset.mem_singleton.mp (hb ▸ Finset.mem_sdiff.mpr ⟨hjT, hj⟩)
            rw [this, ← hxb]; exact hxU
    have hstrictR : ((U ∩ (S ∩ T)).card : ℝ) + ((U ∩ (S ∪ T)).card : ℝ) <
        ((k - 1 : ℕ) : ℝ) + (k : ℝ) := by exact_mod_cast hstrict_nat
    dsimp only [c]
    linarith

private noncomputable def permSumZero {d : ℕ} (σ : Equiv.Perm (Fin (d + 1))) :
    sumZeroSubspace d ≃ₗᵢ[ℝ] sumZeroSubspace d where
  toFun x :=
    ⟨WithLp.equiv 2 (Fin (d + 1) → ℝ) |>.symm (fun j => (x : E1 d) (σ.symm j)), by
      rw [mem_sumZeroSubspace]
      change ∑ j : Fin (d + 1), (x : E1 d) (σ.symm j) = 0
      rw [Equiv.sum_comp σ.symm (fun j => (x : E1 d) j)]
      exact x.2⟩
  invFun x :=
    ⟨WithLp.equiv 2 (Fin (d + 1) → ℝ) |>.symm (fun j => (x : E1 d) (σ j)), by
      rw [mem_sumZeroSubspace]
      change ∑ j : Fin (d + 1), (x : E1 d) (σ j) = 0
      rw [Equiv.sum_comp σ (fun j => (x : E1 d) j)]
      exact x.2⟩
  left_inv x := by apply Subtype.ext; ext j; simp
  right_inv x := by apply Subtype.ext; ext j; simp
  map_add' x y := by apply Subtype.ext; ext j; rfl
  map_smul' r x := by apply Subtype.ext; ext j; rfl
  norm_map' x := by
    change ‖(WithLp.equiv 2 (Fin (d + 1) → ℝ) |>.symm (fun j => (x : E1 d) (σ.symm j)))‖ = ‖(x : E1 d)‖
    rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
    congr 1
    exact Equiv.sum_comp σ.symm (fun j => ‖(x : E1 d) j‖ ^ 2)

private lemma permSumZero_hPt {d k : ℕ} (σ : Equiv.Perm (Fin (d + 1)))
    (S : Finset (Fin (d + 1))) (hS : S.card = k) :
    permSumZero σ (hPt d k S hS) = hPt d k (S.map σ.toEmbedding) (by simp [hS]) := by
  apply Subtype.ext; ext j
  change (hPt d k S hS : E1 d) (σ.symm j) = (hPt d k (S.map σ.toEmbedding) _ : E1 d) j
  simp only [hPt_apply, Finset.mem_map, Equiv.coe_toEmbedding]
  have hiff : σ.symm j ∈ S ↔ ∃ a ∈ S, σ a = j := by
    constructor
    · intro h; exact ⟨σ.symm j, h, σ.apply_symm_apply j⟩
    · rintro ⟨a, ha, rfl⟩; simpa using ha
  by_cases h : σ.symm j ∈ S
  · rw [if_pos h, if_pos (hiff.mp h)]
  · rw [if_neg h, if_neg (fun h' => h (hiff.mpr h'))]

private noncomputable def permHyperIso {d : ℕ} (σ : Equiv.Perm (Fin (d + 1))) :
    EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d) :=
  (isoSumZero d).symm.trans ((permSumZero σ).trans (isoSumZero d))

private lemma permHyperIso_maps_polytope {d k : ℕ} (σ : Equiv.Perm (Fin (d + 1))) :
    (permHyperIso σ).toIsometryEquiv '' polytope (hyperV d k) = polytope (hyperV d k) := by
  apply linearIsometryEquiv_maps_polytope
  ext x
  constructor
  · rintro ⟨y, hy, rfl⟩
    rcases (mem_hyperV_iff d k y).mp hy with ⟨S, hS, rfl⟩
    change isoSumZero d (permSumZero σ ((isoSumZero d).symm (isoSumZero d (hPt d k S hS)))) ∈
      (hyperV d k : Set _)
    rw [LinearIsometryEquiv.symm_apply_apply, permSumZero_hPt]
    exact (mem_hyperV_iff d k _).mpr ⟨S.map σ.toEmbedding, by simp [hS], rfl⟩
  · intro hx
    rcases (mem_hyperV_iff d k x).mp hx with ⟨S, hS, rfl⟩
    refine ⟨isoSumZero d (hPt d k (S.map σ.symm.toEmbedding) (by simp [hS])),
      (mem_hyperV_iff d k _).mpr ⟨S.map σ.symm.toEmbedding, by simp [hS], rfl⟩, ?_⟩
    change isoSumZero d (permSumZero σ ((isoSumZero d).symm (isoSumZero d (hPt d k _ _)))) = _
    rw [LinearIsometryEquiv.symm_apply_apply, permSumZero_hPt]
    congr 1
    have hmap : (S.map σ.symm.toEmbedding).map σ.toEmbedding = S := by
      ext j; simp
    apply Subtype.ext; ext j
    simp only [hPt_apply, hmap]

private lemma exists_perm_map_finset {α : Type*} [Fintype α] [DecidableEq α]
    (S T : Finset α) (hcard : S.card = T.card) :
    ∃ σ : Equiv.Perm α, S.map σ.toEmbedding = T := by
  have h1 : Fintype.card {x // x ∈ S} = Fintype.card {x // x ∈ T} := by
    simp [hcard]
  have h2 : Fintype.card {x // x ∉ S} = Fintype.card {x // x ∉ T} := by
    simp [Fintype.card_subtype_compl, hcard]
  let e1 : {x // x ∈ S} ≃ {x // x ∈ T} := Fintype.equivOfCardEq h1
  let e2 : {x // x ∉ S} ≃ {x // x ∉ T} := Fintype.equivOfCardEq h2
  let σ : Equiv.Perm α :=
    (Equiv.sumCompl (· ∈ S)).symm.trans ((Equiv.sumCongr e1 e2).trans (Equiv.sumCompl (· ∈ T)))
  refine ⟨σ, ?_⟩
  ext y
  simp only [Finset.mem_map, Equiv.coe_toEmbedding]
  constructor
  · rintro ⟨x, hx, rfl⟩
    change ((Equiv.sumCompl (· ∈ T)) ((Equiv.sumCongr e1 e2) ((Equiv.sumCompl (· ∈ S)).symm x))) ∈ T
    rw [Equiv.sumCompl_symm_apply_of_pos hx]
    exact (e1 ⟨x, hx⟩).2
  · intro hy
    refine ⟨(e1.symm ⟨y, hy⟩).1, (e1.symm ⟨y, hy⟩).2, ?_⟩
    change (Equiv.sumCompl (· ∈ T)) ((Equiv.sumCongr e1 e2)
      ((Equiv.sumCompl (· ∈ S)).symm (e1.symm ⟨y, hy⟩).1)) = y
    rw [Equiv.sumCompl_symm_apply_of_pos (e1.symm ⟨y, hy⟩).2]
    simp

private lemma hyperV_isVertexTransitive (d k : ℕ) : IsVertexTransitive (hyperV d k) := by
  intro u hu v hv
  rw [hyperV_vertices] at hu hv
  rcases (mem_hyperV_iff d k u).mp hu with ⟨S, hS, rfl⟩
  rcases (mem_hyperV_iff d k v).mp hv with ⟨T, hT, rfl⟩
  rcases exists_perm_map_finset S T (hS.trans hT.symm) with ⟨σ, hσ⟩
  refine ⟨(permHyperIso σ).toIsometryEquiv, permHyperIso_maps_polytope σ, ?_⟩
  change isoSumZero d (permSumZero σ ((isoSumZero d).symm (isoSumZero d (hPt d k S hS)))) = _
  rw [LinearIsometryEquiv.symm_apply_apply, permSumZero_hPt]
  congr 1
  apply Subtype.ext; ext j; simp only [hPt_apply, hσ]

private lemma hyperV_isEdgeTransitive (d k : ℕ) (hk1 : 1 ≤ k) : IsEdgeTransitive (hyperV d k) := by
  intro u₁ v₁ u₂ v₂ he1 he2
  have hu1 : u₁ ∈ hyperV d k := Finset.mem_coe.mp (by rw [← hyperV_vertices]; exact he1.2.1)
  have hv1 : v₁ ∈ hyperV d k := Finset.mem_coe.mp (by rw [← hyperV_vertices]; exact he1.2.2.1)
  have hu2 : u₂ ∈ hyperV d k := Finset.mem_coe.mp (by rw [← hyperV_vertices]; exact he2.2.1)
  have hv2 : v₂ ∈ hyperV d k := Finset.mem_coe.mp (by rw [← hyperV_vertices]; exact he2.2.2.1)
  rcases (mem_hyperV_iff d k u₁).mp hu1 with ⟨S₁, hS1, rfl⟩
  rcases (mem_hyperV_iff d k v₁).mp hv1 with ⟨T₁, hT1, rfl⟩
  rcases (mem_hyperV_iff d k u₂).mp hu2 with ⟨S₂, hS2, rfl⟩
  rcases (mem_hyperV_iff d k v₂).mp hv2 with ⟨T₂, hT2, rfl⟩
  have hi1 : (S₁ ∩ T₁).card = k - 1 := (hyperV_isEdge_iff d k hk1 hS1 hT1).mp he1
  have hi2 : (S₂ ∩ T₂).card = k - 1 := (hyperV_isEdge_iff d k hk1 hS2 hT2).mp he2
  have hs1 : (S₁ \ T₁).card = 1 := by
    have := Finset.card_sdiff_add_card_inter S₁ T₁; omega
  have ht1 : (T₁ \ S₁).card = 1 := by
    have := Finset.card_sdiff_add_card_inter T₁ S₁; rw [Finset.inter_comm] at this; omega
  have hs2 : (S₂ \ T₂).card = 1 := by
    have := Finset.card_sdiff_add_card_inter S₂ T₂; omega
  have ht2 : (T₂ \ S₂).card = 1 := by
    have := Finset.card_sdiff_add_card_inter T₂ S₂; rw [Finset.inter_comm] at this; omega
  rcases Finset.card_eq_one.mp hs1 with ⟨a₁, ha1⟩
  rcases Finset.card_eq_one.mp ht1 with ⟨b₁, hb1⟩
  rcases Finset.card_eq_one.mp hs2 with ⟨a₂, ha2⟩
  rcases Finset.card_eq_one.mp ht2 with ⟨b₂, hb2⟩
  have hmem_a1 : a₁ ∈ S₁ \ T₁ := ha1 ▸ Finset.mem_singleton_self a₁
  have hmem_b1 : b₁ ∈ T₁ \ S₁ := hb1 ▸ Finset.mem_singleton_self b₁
  have hmem_a2 : a₂ ∈ S₂ \ T₂ := ha2 ▸ Finset.mem_singleton_self a₂
  have hmem_b2 : b₂ ∈ T₂ \ S₂ := hb2 ▸ Finset.mem_singleton_self b₂
  -- Step 1: map S₁ ∩ T₁ to S₂ ∩ T₂
  rcases exists_perm_map_finset (S₁ ∩ T₁) (S₂ ∩ T₂) (hi1.trans hi2.symm) with ⟨σ₁, hσ1⟩
  let a₁' := σ₁ a₁
  let b₁' := σ₁ b₁
  have ha1'_not : a₁' ∉ S₂ ∩ T₂ := by
    rw [← hσ1, Finset.mem_map]; rintro ⟨x, hx, h⟩
    have := σ₁.injective h; subst this
    exact (Finset.mem_sdiff.mp hmem_a1).2 (Finset.mem_inter.mp hx).2
  have hb1'_not : b₁' ∉ S₂ ∩ T₂ := by
    rw [← hσ1, Finset.mem_map]; rintro ⟨x, hx, h⟩
    have := σ₁.injective h; subst this
    exact (Finset.mem_sdiff.mp hmem_b1).2 (Finset.mem_inter.mp hx).1
  have hab1' : a₁' ≠ b₁' := fun h =>
    (Finset.mem_sdiff.mp hmem_b1).2 (σ₁.injective h ▸ (Finset.mem_sdiff.mp hmem_a1).1)
  have ha2_not : a₂ ∉ S₂ ∩ T₂ := fun h => (Finset.mem_sdiff.mp hmem_a2).2 (Finset.mem_inter.mp h).2
  have hb2_not : b₂ ∉ S₂ ∩ T₂ := fun h => (Finset.mem_sdiff.mp hmem_b2).2 (Finset.mem_inter.mp h).1
  have hab2 : a₂ ≠ b₂ := fun h =>
    (Finset.mem_sdiff.mp hmem_b2).2 (h ▸ (Finset.mem_sdiff.mp hmem_a2).1)
  -- Step 2: swap a₁' -> a₂ and b₁' -> b₂ fixing S₂ ∩ T₂
  let τ₁ : Equiv.Perm (Fin (d + 1)) := Equiv.swap a₁' a₂
  let τ₂ : Equiv.Perm (Fin (d + 1)) := Equiv.swap (τ₁ b₁') b₂
  let σ : Equiv.Perm (Fin (d + 1)) := σ₁.trans (τ₁.trans τ₂)
  have hτ₁_fix : ∀ x ∈ S₂ ∩ T₂, τ₁ x = x := fun x hx =>
    Equiv.swap_apply_of_ne_of_ne (fun h => ha1'_not (h ▸ hx)) (fun h => ha2_not (h ▸ hx))
  have hτ₁_b1' : τ₁ b₁' ∉ S₂ ∩ T₂ := by
    intro h
    have : b₁' ∈ S₂ ∩ T₂ := by
      have hinv : τ₁ (τ₁ b₁') = b₁' := by
        dsimp [τ₁]
        by_cases h1 : b₁' = a₁'
        · rw [h1, Equiv.swap_apply_left, Equiv.swap_apply_right]
        · by_cases h2 : b₁' = a₂
          · rw [h2, Equiv.swap_apply_right, Equiv.swap_apply_left]
          · rw [Equiv.swap_apply_of_ne_of_ne h1 h2, Equiv.swap_apply_of_ne_of_ne h1 h2]
      have hfix := hτ₁_fix (τ₁ b₁') h
      rw [hinv] at hfix
      rw [hfix]
      exact h
    exact hb1'_not this
  have hτ₁_b1'_ne_a2 : τ₁ b₁' ≠ a₂ := by
    intro h
    have := τ₁.injective (h.trans (Equiv.swap_apply_left a₁' a₂).symm)
    exact hab1' this.symm
  have hτ₂_fix : ∀ x ∈ S₂ ∩ T₂, τ₂ x = x := fun x hx =>
    Equiv.swap_apply_of_ne_of_ne (fun h => hτ₁_b1' (h ▸ hx)) (fun h => hb2_not (h ▸ hx))
  have hσ_inter : ∀ x ∈ S₁ ∩ T₁, σ x ∈ S₂ ∩ T₂ := by
    intro x hx
    have hx1 : σ₁ x ∈ S₂ ∩ T₂ := by rw [← hσ1]; exact Finset.mem_map_of_mem _ hx
    change τ₂ (τ₁ (σ₁ x)) ∈ S₂ ∩ T₂
    rw [hτ₁_fix _ hx1, hτ₂_fix _ hx1]
    exact hx1
  have hσ_a1 : σ a₁ = a₂ := by
    change τ₂ (τ₁ a₁') = a₂
    rw [Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne hτ₁_b1'_ne_a2.symm hab2]
  have hσ_b1 : σ b₁ = b₂ := by
    change τ₂ (τ₁ b₁') = b₂
    exact Equiv.swap_apply_left _ _
  have hσ_S1 : S₁.map σ.toEmbedding = S₂ := by
    apply Finset.eq_of_subset_of_card_le
    · intro y hy
      rcases Finset.mem_map.mp hy with ⟨x, hx, rfl⟩
      by_cases hxT : x ∈ T₁
      · exact (Finset.mem_inter.mp (hσ_inter x (Finset.mem_inter.mpr ⟨hx, hxT⟩))).1
      · have hx_eq : x = a₁ := Finset.mem_singleton.mp (ha1 ▸ Finset.mem_sdiff.mpr ⟨hx, hxT⟩)
        rw [hx_eq]
        change σ a₁ ∈ S₂
        rw [hσ_a1]
        exact (Finset.mem_sdiff.mp hmem_a2).1
    · rw [Finset.card_map, hS1, hS2]
  have hσ_T1 : T₁.map σ.toEmbedding = T₂ := by
    apply Finset.eq_of_subset_of_card_le
    · intro y hy
      rcases Finset.mem_map.mp hy with ⟨x, hx, rfl⟩
      by_cases hxS : x ∈ S₁
      · exact (Finset.mem_inter.mp (hσ_inter x (Finset.mem_inter.mpr ⟨hxS, hx⟩))).2
      · have hx_eq : x = b₁ := Finset.mem_singleton.mp (hb1 ▸ Finset.mem_sdiff.mpr ⟨hx, hxS⟩)
        rw [hx_eq]
        change σ b₁ ∈ T₂
        rw [hσ_b1]
        exact (Finset.mem_sdiff.mp hmem_b2).1
    · rw [Finset.card_map, hT1, hT2]
  refine ⟨(permHyperIso σ).toIsometryEquiv, permHyperIso_maps_polytope σ, ?_⟩
  have hmap1 : (permHyperIso σ).toIsometryEquiv (isoSumZero d (hPt d k S₁ hS1)) =
      isoSumZero d (hPt d k S₂ hS2) := by
    change isoSumZero d (permSumZero σ ((isoSumZero d).symm (isoSumZero d (hPt d k S₁ hS1)))) = _
    rw [LinearIsometryEquiv.symm_apply_apply, permSumZero_hPt]
    congr 1; apply Subtype.ext; ext j; simp only [hPt_apply, hσ_S1]
  have hmap2 : (permHyperIso σ).toIsometryEquiv (isoSumZero d (hPt d k T₁ hT1)) =
      isoSumZero d (hPt d k T₂ hT2) := by
    change isoSumZero d (permSumZero σ ((isoSumZero d).symm (isoSumZero d (hPt d k T₁ hT1)))) = _
    rw [LinearIsometryEquiv.symm_apply_apply, permSumZero_hPt]
    congr 1; apply Subtype.ext; ext j; simp only [hPt_apply, hσ_T1]
  rw [hmap1, hmap2]

private lemma choose_strictMono_half (n : ℕ) {a b : ℕ} (hab : a < b) (hb : b ≤ n / 2) :
    n.choose a < n.choose b := by
  have hstep : ∀ k, k + 1 ≤ n / 2 → n.choose k < n.choose (k + 1) := by
    intro k hk
    have hmul : n.choose (k + 1) * (k + 1) = n.choose k * (n - k) :=
      Nat.choose_succ_right_eq n k
    have hpos : 0 < n.choose k := Nat.choose_pos (by omega)
    have hlt : k + 1 < n - k := by omega
    nlinarith
  induction b with
  | zero => omega
  | succ b ih =>
    by_cases h : a = b
    · subst h; exact hstep a hb
    · exact lt_trans (ih (by omega) (by omega)) (hstep b hb)

private lemma part1 :
    ∀ d : ℕ, 2 ≤ d →
      ∃ F : Fin ((d + 1) / 2) → Finset (EuclideanSpace ℝ (Fin d)),
        (∀ i, IsFullDim (F i) ∧ IsVertexTransitive (F i) ∧ IsEdgeTransitive (F i)) ∧
        Function.Injective (fun i => (vertices (F i)).ncard) := by
  intro d hd
  refine ⟨fun i => hyperV d (i.val + 1), ?_, ?_⟩
  · intro i
    exact ⟨hyperV_isFullDim d (i.val + 1) (by omega) (by omega),
      hyperV_isVertexTransitive d (i.val + 1),
      hyperV_isEdgeTransitive d (i.val + 1) (by omega)⟩
  · intro i j hij
    simp only [hyperV_ncard] at hij
    by_contra hne
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
    · exact ne_of_lt (choose_strictMono_half (d + 1) (by omega) (by omega)) hij
    · exact ne_of_gt (choose_strictMono_half (d + 1) (by omega) (by omega)) hij

/-! ### Part 2: Products of Regular `n`-gons `P_n^m ⊂ ℝ^(2m)` for all `m ≥ 1` -/

private noncomputable def ang (n : ℕ) (j : ZMod n) : ℝ :=
  2 * Real.pi * (j.val : ℝ) / (n : ℝ)

private noncomputable def regX (n : ℕ) (j : ZMod n) : ℝ := Real.cos (ang n j)
private noncomputable def regY (n : ℕ) (j : ZMod n) : ℝ := Real.sin (ang n j)

private lemma ang_add_cos (n : ℕ) [NeZero n] (a b : ZMod n) :
    Real.cos (ang n (a + b)) = Real.cos (ang n a + ang n b) := by
  have hn : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  have hval : ((a + b).val : ℝ) = (a.val : ℝ) + (b.val : ℝ) -
      (((a.val + b.val) / n : ℕ) : ℝ) * (n : ℝ) := by
    have hdiv := Nat.div_add_mod (a.val + b.val) n
    have hmod : (a + b).val = (a.val + b.val) % n := ZMod.val_add a b
    rw [hmod]
    have hcast : ((n * ((a.val + b.val) / n) + (a.val + b.val) % n : ℕ) : ℝ) =
        ((a.val + b.val : ℕ) : ℝ) := by exact_mod_cast hdiv
    push_cast at hcast
    linarith
  have hdiff : ang n (a + b) = ang n a + ang n b -
      (((a.val + b.val) / n : ℕ) : ℝ) * (2 * Real.pi) := by
    simp only [ang, hval]
    field_simp [hn]
  rw [hdiff, sub_eq_add_neg, ← neg_mul]
  convert Real.cos_add_int_mul_two_pi (ang n a + ang n b) (-(((a.val + b.val) / n : ℕ) : ℤ)) using 2
  rw [Int.cast_neg, Int.cast_natCast]

private lemma ang_add_sin (n : ℕ) [NeZero n] (a b : ZMod n) :
    Real.sin (ang n (a + b)) = Real.sin (ang n a + ang n b) := by
  have hn : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  have hval : ((a + b).val : ℝ) = (a.val : ℝ) + (b.val : ℝ) -
      (((a.val + b.val) / n : ℕ) : ℝ) * (n : ℝ) := by
    have hdiv := Nat.div_add_mod (a.val + b.val) n
    have hmod : (a + b).val = (a.val + b.val) % n := ZMod.val_add a b
    rw [hmod]
    have hcast : ((n * ((a.val + b.val) / n) + (a.val + b.val) % n : ℕ) : ℝ) =
        ((a.val + b.val : ℕ) : ℝ) := by exact_mod_cast hdiv
    push_cast at hcast
    linarith
  have hdiff : ang n (a + b) = ang n a + ang n b -
      (((a.val + b.val) / n : ℕ) : ℝ) * (2 * Real.pi) := by
    simp only [ang, hval]
    field_simp [hn]
  rw [hdiff, sub_eq_add_neg, ← neg_mul]
  convert Real.sin_add_int_mul_two_pi (ang n a + ang n b) (-(((a.val + b.val) / n : ℕ) : ℤ)) using 2
  rw [Int.cast_neg, Int.cast_natCast]

private lemma zmod_val_neg {n : ℕ} [NeZero n] {a : ZMod n} (ha : a ≠ 0) :
    (-a).val = n - a.val := by
  have hpos : 0 < a.val := Nat.pos_of_ne_zero (fun h => ha ((ZMod.val_eq_zero a).mp h))
  have hpos2 : 0 < (-a).val := Nat.pos_of_ne_zero (fun h => ha (neg_eq_zero.mp ((ZMod.val_eq_zero (-a)).mp h)))
  have hadd : (a + (-a)).val = 0 := by simp
  rw [ZMod.val_add] at hadd
  have hlt1 : a.val < n := a.val_lt
  have hlt2 : (-a).val < n := (-a).val_lt
  set q := (a.val + (-a).val) / n
  have hdiv : n * q = a.val + (-a).val := by
    have := Nat.div_add_mod (a.val + (-a).val) n
    rw [hadd, add_zero] at this
    exact this
  have hq : q = 1 := by
    rcases Nat.eq_zero_or_pos q with h0 | hposq
    · rw [h0, mul_zero] at hdiv; omega
    · rcases Nat.lt_or_ge q 2 with hlt2 | hge2
      · omega
      · nlinarith
  rw [hq, mul_one] at hdiv; omega

private lemma ang_neg_cos (n : ℕ) [NeZero n] (a : ZMod n) :
    Real.cos (ang n (-a)) = Real.cos (ang n a) := by
  have h1 := ang_add_cos n a (-a)
  rw [add_neg_cancel, show ang n (0 : ZMod n) = 0 by simp [ang]] at h1
  have h2 : Real.cos (ang n (-a)) = Real.cos (-ang n a) := by
    have hn : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
    by_cases ha : a = 0
    · subst ha; simp [ang]
    · have hv : (-a).val = n - a.val := zmod_val_neg ha
      have hlt : a.val < n := a.val_lt
      have hcast : (((-a).val : ℕ) : ℝ) = (n : ℝ) - (a.val : ℝ) := by
        rw [hv, Nat.cast_sub (le_of_lt hlt)]
      have hdiff : ang n (-a) = -ang n a + (1 : ℤ) * (2 * Real.pi) := by
        simp only [ang, hcast, Int.cast_one, one_mul]
        field_simp [hn]
        ring
      rw [hdiff, Real.cos_add_int_mul_two_pi]
  rw [h2, Real.cos_neg]

private lemma ang_neg_sin (n : ℕ) [NeZero n] (a : ZMod n) :
    Real.sin (ang n (-a)) = -Real.sin (ang n a) := by
  have hn : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  by_cases ha : a = 0
  · subst ha; simp [ang]
  · have hv : (-a).val = n - a.val := zmod_val_neg ha
    have hlt : a.val < n := a.val_lt
    have hcast : (((-a).val : ℕ) : ℝ) = (n : ℝ) - (a.val : ℝ) := by
      rw [hv, Nat.cast_sub (le_of_lt hlt)]
    have hdiff : ang n (-a) = -ang n a + (1 : ℤ) * (2 * Real.pi) := by
      simp only [ang, hcast, Int.cast_one, one_mul]
      field_simp [hn]
      ring
    rw [hdiff, Real.sin_add_int_mul_two_pi, Real.sin_neg]

private lemma reg_dot (n : ℕ) [NeZero n] (a b : ZMod n) :
    regX n a * regX n b + regY n a * regY n b = Real.cos (ang n (b - a)) := by
  simp only [regX, regY, sub_eq_add_neg, ang_add_cos, Real.cos_add, ang_neg_cos, ang_neg_sin]
  ring

private lemma cos_ang_lt_one (n : ℕ) [NeZero n] {a : ZMod n} (ha : a ≠ 0) :
    Real.cos (ang n a) < 1 := by
  have hlt1 : Real.cos (ang n a) ≤ 1 := Real.cos_le_one _
  have hne : Real.cos (ang n a) ≠ 1 := by
    intro h
    have hpos : 0 < ang n a := by
      have hv : 0 < a.val := Nat.pos_of_ne_zero (fun h0 => ha ((ZMod.val_eq_zero a).mp h0))
      have hvR : (0 : ℝ) < (a.val : ℝ) := by exact_mod_cast hv
      have hnR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne n)
      have hpi : 0 < Real.pi := Real.pi_pos
      unfold ang; positivity
    have hlt2pi : ang n a < 2 * Real.pi := by
      have hv : a.val < n := a.val_lt
      have hvR : (a.val : ℝ) < (n : ℝ) := by exact_mod_cast hv
      have hnR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne n)
      have hpi : 0 < Real.pi := Real.pi_pos
      unfold ang
      rw [div_lt_iff₀ hnR]
      nlinarith
    have hcos_lt : Real.cos (ang n a) < Real.cos 0 := by
      by_cases hle : ang n a ≤ Real.pi
      · exact Real.strictAntiOn_cos (Set.left_mem_Icc.mpr Real.pi_pos.le) ⟨hpos.le, hle⟩ hpos
      · push Not at hle
        rw [← Real.cos_two_pi_sub]
        have h1 : 0 < 2 * Real.pi - ang n a := by linarith
        have h2 : 2 * Real.pi - ang n a < Real.pi := by linarith
        exact Real.strictAntiOn_cos (Set.left_mem_Icc.mpr Real.pi_pos.le) ⟨h1.le, h2.le⟩ h1
    rw [Real.cos_zero] at hcos_lt
    linarith
  exact lt_of_le_of_ne hlt1 hne

private lemma cos_ang_lt_cos_step (n : ℕ) (hn : 3 ≤ n) {a : ZMod n}
    (ha0 : a ≠ 0) (ha1 : a ≠ 1) (han1 : a ≠ -1) :
    Real.cos (ang n a) < Real.cos (2 * Real.pi / (n : ℝ)) := by
  have : NeZero n := ⟨by omega⟩
  have hnR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hpi : 0 < Real.pi := Real.pi_pos
  have hv_pos : 1 ≤ a.val := Nat.one_le_iff_ne_zero.mpr (fun h0 => ha0 ((ZMod.val_eq_zero a).mp h0))
  have hv_ne1 : a.val ≠ 1 := by
    intro h1
    apply ha1
    rw [← ZMod.natCast_zmod_val a, h1, Nat.cast_one]
  have hv_ne_n1 : a.val ≠ n - 1 := by
    intro h1
    apply han1
    have : (-1 : ZMod n).val = n - 1 := by
      have : Fact (1 < n) := ⟨by omega⟩
      have h10 : (1 : ZMod n) ≠ 0 := by intro h; have := congrArg ZMod.val h; simp [ZMod.val_one] at this
      rw [zmod_val_neg h10, ZMod.val_one]
    rw [← ZMod.natCast_zmod_val a, h1, ← this, ZMod.natCast_zmod_val]
  have hv_ge2 : 2 ≤ a.val := by omega
  have hv_le_n2 : a.val ≤ n - 2 := by have := a.val_lt; omega
  have hstep_le_pi : 2 * Real.pi / (n : ℝ) ≤ Real.pi := by
    rw [div_le_iff₀ hnR]
    have hn3 : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    nlinarith
  have hstep_pos : 0 ≤ 2 * Real.pi / (n : ℝ) := by positivity
  have h2step : 2 * Real.pi / (n : ℝ) < ang n a := by
    unfold ang
    rw [div_lt_div_iff_of_pos_right hnR]
    have hv2 : (2 : ℝ) ≤ (a.val : ℝ) := by exact_mod_cast hv_ge2
    nlinarith
  have h2step_upper : ang n a < 2 * Real.pi - 2 * Real.pi / (n : ℝ) := by
    unfold ang
    have hv_ub : (a.val : ℝ) ≤ (n : ℝ) - 2 := by
      have hcast : ((n - 2 : ℕ) : ℝ) = (n : ℝ) - 2 := Nat.cast_sub (by omega)
      rw [← hcast]; exact_mod_cast hv_le_n2
    have : 2 * Real.pi * (a.val : ℝ) / (n : ℝ) ≤ 2 * Real.pi * ((n : ℝ) - 2) / (n : ℝ) :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hv_ub (by positivity)) hnR.le
    have hlt2 : 2 * Real.pi * ((n : ℝ) - 2) / (n : ℝ) < 2 * Real.pi - 2 * Real.pi / (n : ℝ) := by
      have : 2 * Real.pi - 2 * Real.pi / (n : ℝ) - 2 * Real.pi * ((n : ℝ) - 2) / (n : ℝ) =
          2 * Real.pi / (n : ℝ) := by field_simp [hnR.ne']; ring
      linarith [show (0 : ℝ) < 2 * Real.pi / (n : ℝ) by positivity]
    linarith
  by_cases hle : ang n a ≤ Real.pi
  · exact Real.strictAntiOn_cos ⟨hstep_pos, hstep_le_pi⟩ ⟨by linarith, hle⟩ h2step
  · push Not at hle
    rw [← Real.cos_two_pi_sub]
    have hlt_pi : 2 * Real.pi - ang n a < Real.pi := by linarith
    have hgt_step : 2 * Real.pi / (n : ℝ) < 2 * Real.pi - ang n a := by linarith
    exact Real.strictAntiOn_cos ⟨hstep_pos, hstep_le_pi⟩ ⟨by linarith, hlt_pi.le⟩ hgt_step

private noncomputable def prodPt (m n : ℕ) (f : Fin m → ZMod n) :
    EuclideanSpace ℝ (Fin (2 * m)) :=
  WithLp.equiv 2 (Fin (2 * m) → ℝ) |>.symm fun i =>
    if i.val % 2 = 0 then regX n (f ⟨i.val / 2, by omega⟩)
    else regY n (f ⟨i.val / 2, by omega⟩)

private lemma prodPt_even (m n : ℕ) (f : Fin m → ZMod n) (r : Fin m) :
    prodPt m n f ⟨2 * r.val, by omega⟩ = regX n (f r) := by
  simp [prodPt]

private lemma prodPt_odd (m n : ℕ) (f : Fin m → ZMod n) (r : Fin m) :
    prodPt m n f ⟨2 * r.val + 1, by omega⟩ = regY n (f r) := by
  have hdiv : (⟨(2 * r.val + 1) / 2, by omega⟩ : Fin m) = r := by ext; dsimp; omega
  simp [prodPt, hdiv]

private lemma prodPt_injective (m n : ℕ) [NeZero n] : Function.Injective (prodPt m n) := by
  intro f g h
  funext r
  have hx : regX n (f r) = regX n (g r) := by
    have := congrArg (fun v : EuclideanSpace ℝ (Fin (2 * m)) => v ⟨2 * r.val, by omega⟩) h
    simpa [prodPt_even] using this
  have hy : regY n (f r) = regY n (g r) := by
    have := congrArg (fun v : EuclideanSpace ℝ (Fin (2 * m)) => v ⟨2 * r.val + 1, by omega⟩) h
    simpa [prodPt_odd] using this
  have hdot : Real.cos (ang n (g r - f r)) = 1 := by
    rw [← reg_dot, ← hx, ← hy, regX, regY, ← sq, ← sq]
    exact Real.cos_sq_add_sin_sq (ang n (f r))
  by_contra hne
  have hsub : g r - f r ≠ 0 := sub_ne_zero.mpr (Ne.symm hne)
  linarith [cos_ang_lt_one n hsub]

private noncomputable def prodV (m n : ℕ) [NeZero n] : Finset (EuclideanSpace ℝ (Fin (2 * m))) :=
  Finset.univ.image (prodPt m n)

private lemma prodV_vertices (m n : ℕ) [NeZero n] :
    vertices (prodV m n) = (prodV m n : Set (EuclideanSpace ℝ (Fin (2 * m)))) := by
  apply Set.Subset.antisymm extremePoints_convexHull_subset
  intro x hx
  rcases Finset.mem_image.mp (Finset.mem_coe.mp hx) with ⟨f, _, rfl⟩
  let ℓ : EuclideanSpace ℝ (Fin (2 * m)) →ₗ[ℝ] ℝ :=
    { toFun := fun v => ∑ r : Fin m,
        (regX n (f r) * v ⟨2 * r.val, by omega⟩ + regY n (f r) * v ⟨2 * r.val + 1, by omega⟩)
      map_add' := fun u v => by simp [mul_add, Finset.sum_add_distrib]; ring
      map_smul' := fun c u => by simp [Finset.mul_sum, mul_add]; congr 1; ext r; ring }
  have hval : ∀ g : Fin m → ZMod n, ℓ (prodPt m n g) = ∑ r : Fin m, Real.cos (ang n (g r - f r)) := by
    intro g
    simp only [ℓ, LinearMap.coe_mk, AddHom.coe_mk, prodPt_even, prodPt_odd, reg_dot]
  apply exposed_singleton_mem_vertices (prodV m n) (Finset.mem_coe.mp hx) ℓ
  intro w hw hne
  rcases Finset.mem_image.mp hw with ⟨g, _, rfl⟩
  rw [hval g, hval f]
  have hfg : g ≠ f := fun h => hne (by subst h; rfl)
  have hex : ∃ r : Fin m, g r ≠ f r := by
    by_contra hall; push Not at hall; exact hfg (funext hall)
  rcases hex with ⟨r₀, hr₀⟩
  apply Finset.sum_lt_sum
  · intro r _
    rw [sub_self, show ang n (0 : ZMod n) = 0 by simp [ang], Real.cos_zero]
    exact Real.cos_le_one _
  · refine ⟨r₀, Finset.mem_univ r₀, ?_⟩
    rw [sub_self, show ang n (0 : ZMod n) = 0 by simp [ang], Real.cos_zero]
    exact cos_ang_lt_one n (sub_ne_zero.mpr hr₀)

private lemma prodV_ncard (m n : ℕ) [NeZero n] :
    (vertices (prodV m n)).ncard = n ^ m := by
  rw [prodV_vertices m n, Set.ncard_coe_finset, prodV,
    Finset.card_image_of_injective _ (prodPt_injective m n),
    Finset.card_univ, Fintype.card_fun, ZMod.card, Fintype.card_fin]

private lemma prodV_isFullDim (m n : ℕ) [NeZero n] (hn : 3 ≤ n) : IsFullDim (prodV m n) := by
  have hne : (prodV m n).Nonempty := ⟨prodPt m n 0, Finset.mem_image_of_mem _ (Finset.mem_univ 0)⟩
  apply isFullDim_of_vectorSpan_eq_top _ hne
  rw [eq_top_iff]
  intro x _
  -- Show each standard basis vector e_i is in vectorSpan
  let θ : ℝ := 2 * Real.pi / (n : ℝ)
  have hnR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hn3 : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hθ_pos : 0 < θ := by dsimp [θ]; positivity
  have hθ_lt_pi : θ < Real.pi := by
    dsimp [θ]; rw [div_lt_iff₀ hnR]; nlinarith [Real.pi_pos]
  have hsin_pos : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ_pos hθ_lt_pi
  have hcos_lt1 : Real.cos θ < 1 := by
    rw [← Real.cos_zero]
    exact Real.strictAntiOn_cos (Set.left_mem_Icc.mpr Real.pi_pos.le) ⟨hθ_pos.le, hθ_lt_pi.le⟩ hθ_pos
  have hdet_ne : (Real.cos θ - 1) * Real.sin (2 * θ) - Real.sin θ * (Real.cos (2 * θ) - 1) ≠ 0 := by
    have hsin2 : Real.sin (2 * θ) = 2 * Real.sin θ * Real.cos θ := Real.sin_two_mul θ
    have hcos2 : Real.cos (2 * θ) = 2 * Real.cos θ ^ 2 - 1 := Real.cos_two_mul θ
    rw [hsin2, hcos2]
    have hfact : (Real.cos θ - 1) * (2 * Real.sin θ * Real.cos θ) -
        Real.sin θ * (2 * Real.cos θ ^ 2 - 1 - 1) = 2 * Real.sin θ * (1 - Real.cos θ) := by ring
    rw [hfact]
    have h1mc : 0 < 1 - Real.cos θ := by linarith
    positivity
  have hang0 : ang n (0 : ZMod n) = 0 := by simp [ang]
  have hang1 : ang n (1 : ZMod n) = θ := by
    have : Fact (1 < n) := ⟨by omega⟩
    simp only [ang, θ, ZMod.val_one, Nat.cast_one, mul_one]
  have hang2 : ang n (2 : ZMod n) = 2 * θ := by
    have hv2 : (2 : ZMod n).val = 2 := by simpa using ZMod.val_natCast_of_lt (by omega : 2 < n)
    simp only [ang, θ, hv2, Nat.cast_ofNat]
    ring
  have hbasis_mem : ∀ i : Fin (2 * m), EuclideanSpace.single i (1 : ℝ) ∈ vectorSpan ℝ (prodV m n : Set (EuclideanSpace ℝ (Fin (2 * m)))) := by
    intro i
    let r : Fin m := ⟨i.val / 2, by omega⟩
    let f1 : Fin m → ZMod n := Function.update 0 r 1
    let f2 : Fin m → ZMod n := Function.update 0 r 2
    let u1 : EuclideanSpace ℝ (Fin (2 * m)) := prodPt m n f1 - prodPt m n 0
    let u2 : EuclideanSpace ℝ (Fin (2 * m)) := prodPt m n f2 - prodPt m n 0
    have hu1 : u1 ∈ vectorSpan ℝ (prodV m n : Set (EuclideanSpace ℝ (Fin (2 * m)))) :=
      vsub_mem_vectorSpan ℝ (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ (Finset.mem_univ f1)))
        (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ (Finset.mem_univ 0)))
    have hu2 : u2 ∈ vectorSpan ℝ (prodV m n : Set (EuclideanSpace ℝ (Fin (2 * m)))) :=
      vsub_mem_vectorSpan ℝ (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ (Finset.mem_univ f2)))
        (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ (Finset.mem_univ 0)))
    let a1 := Real.cos θ - 1
    let b1 := Real.sin θ
    let a2 := Real.cos (2 * θ) - 1
    let b2 := Real.sin (2 * θ)
    let D := a1 * b2 - b1 * a2
    have hD : D ≠ 0 := hdet_ne
    have hu1_eq : u1 = a1 • EuclideanSpace.single ⟨2 * r.val, by omega⟩ (1 : ℝ) +
        b1 • EuclideanSpace.single ⟨2 * r.val + 1, by omega⟩ (1 : ℝ) := by
      ext j
      simp only [u1, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
        PiLp.single_apply]
      by_cases hj1 : j = ⟨2 * r.val, by omega⟩
      · subst hj1
        have hne1 : (⟨2 * r.val, by omega⟩ : Fin (2 * m)) ≠ ⟨2 * r.val + 1, by omega⟩ := by
          intro h; have := congrArg Fin.val h; dsimp at this; omega
        simp [prodPt_even, hne1, f1, regX, hang0, hang1, a1]
      · by_cases hj2 : j = ⟨2 * r.val + 1, by omega⟩
        · subst hj2
          simp [prodPt_odd, hj1, f1, regY, hang0, hang1, b1]
        · have hrne : (⟨j.val / 2, by omega⟩ : Fin m) ≠ r := by
            intro h; have hv := congrArg Fin.val h; dsimp at hv
            by_cases hm : j.val % 2 = 0
            · exact hj1 (by ext; dsimp; omega)
            · exact hj2 (by ext; dsimp; omega)
          simp [hj1, hj2, prodPt, f1, Function.update_of_ne hrne]
    have hu2_eq : u2 = a2 • EuclideanSpace.single ⟨2 * r.val, by omega⟩ (1 : ℝ) +
        b2 • EuclideanSpace.single ⟨2 * r.val + 1, by omega⟩ (1 : ℝ) := by
      ext j
      simp only [u2, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
        PiLp.single_apply]
      by_cases hj1 : j = ⟨2 * r.val, by omega⟩
      · subst hj1
        have hne1 : (⟨2 * r.val, by omega⟩ : Fin (2 * m)) ≠ ⟨2 * r.val + 1, by omega⟩ := by
          intro h; have := congrArg Fin.val h; dsimp at this; omega
        simp [prodPt_even, hne1, f2, regX, hang0, hang2, a2]
      · by_cases hj2 : j = ⟨2 * r.val + 1, by omega⟩
        · subst hj2
          simp [prodPt_odd, hj1, f2, regY, hang0, hang2, b2]
        · have hrne : (⟨j.val / 2, by omega⟩ : Fin m) ≠ r := by
            intro h; have hv := congrArg Fin.val h; dsimp at hv
            by_cases hm : j.val % 2 = 0
            · exact hj1 (by ext; dsimp; omega)
            · exact hj2 (by ext; dsimp; omega)
          simp [hj1, hj2, prodPt, f2, Function.update_of_ne hrne]
    by_cases hmod : i.val % 2 = 0
    · have hi : i = ⟨2 * r.val, by omega⟩ := by ext; dsimp [r]; omega
      rw [hi]
      have hcomb : EuclideanSpace.single (⟨2 * r.val, by omega⟩ : Fin (2 * m)) (1 : ℝ) =
          (b2 / D) • u1 + (-b1 / D) • u2 := by
        rw [hu1_eq, hu2_eq]
        ext j
        simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
        have h1 : b2 / D * a1 + -b1 / D * a2 = 1 := by field_simp [hD]; dsimp [D]; ring
        have h2 : b2 / D * b1 + -b1 / D * b2 = 0 := by field_simp [hD]; ring
        linear_combination -(EuclideanSpace.single (⟨2 * r.val, by omega⟩ : Fin (2 * m)) (1 : ℝ) j) * h1 -
          (EuclideanSpace.single (⟨2 * r.val + 1, by omega⟩ : Fin (2 * m)) (1 : ℝ) j) * h2
      rw [hcomb]
      exact Submodule.add_mem _ (Submodule.smul_mem _ _ hu1) (Submodule.smul_mem _ _ hu2)
    · have hi : i = ⟨2 * r.val + 1, by omega⟩ := by ext; dsimp [r]; omega
      rw [hi]
      have hcomb : EuclideanSpace.single (⟨2 * r.val + 1, by omega⟩ : Fin (2 * m)) (1 : ℝ) =
          (-a2 / D) • u1 + (a1 / D) • u2 := by
        rw [hu1_eq, hu2_eq]
        ext j
        simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
        have h1 : -a2 / D * a1 + a1 / D * a2 = 0 := by field_simp [hD]; ring
        have h2 : -a2 / D * b1 + a1 / D * b2 = 1 := by field_simp [hD]; dsimp [D]; ring
        linear_combination -(EuclideanSpace.single (⟨2 * r.val, by omega⟩ : Fin (2 * m)) (1 : ℝ) j) * h1 -
          (EuclideanSpace.single (⟨2 * r.val + 1, by omega⟩ : Fin (2 * m)) (1 : ℝ) j) * h2
      rw [hcomb]
      exact Submodule.add_mem _ (Submodule.smul_mem _ _ hu1) (Submodule.smul_mem _ _ hu2)
  have hx_eq : x = ∑ i : Fin (2 * m), x i • EuclideanSpace.single i (1 : ℝ) := by
    ext j
    have hsum_apply : ∀ (s : Finset (Fin (2 * m))) (g : Fin (2 * m) → EuclideanSpace ℝ (Fin (2 * m))),
        (∑ i ∈ s, g i) j = ∑ i ∈ s, g i j := fun s g => by
      induction s using Finset.cons_induction with
      | empty => rfl
      | cons u t hu ih => simp
    rw [hsum_apply]
    simp
  rw [hx_eq]
  exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (hbasis_mem i)

private lemma reg_chord_interior (n : ℕ) (hn : 3 ≤ n) {k : ZMod n}
    (hk0 : k ≠ 0) (hk1 : k ≠ 1) (hkn1 : k ≠ -1) :
    ∃ (t s : ℝ), 0 < t ∧ t < 1 ∧ 0 < s ∧ s < 1 ∧
      (1 - t) * regX n 0 + t * regX n k = s * regX n 1 + (1 - s) * regX n (-1) ∧
      (1 - t) * regY n 0 + t * regY n k = s * regY n 1 + (1 - s) * regY n (-1) := by
  have : NeZero n := ⟨by omega⟩
  let θ : ℝ := 2 * Real.pi / (n : ℝ)
  let φ : ℝ := ang n k
  have hnR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hn3 : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hθ_pos : 0 < θ := by dsimp [θ]; positivity
  have hθ_lt_pi : θ < Real.pi := by dsimp [θ]; rw [div_lt_iff₀ hnR]; nlinarith [Real.pi_pos]
  have hsinθ : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ_pos hθ_lt_pi
  have hcosθ_lt1 : Real.cos θ < 1 := by
    rw [← Real.cos_zero]
    exact Real.strictAntiOn_cos (Set.left_mem_Icc.mpr Real.pi_pos.le) ⟨hθ_pos.le, hθ_lt_pi.le⟩ hθ_pos
  have hcosφ_lt : Real.cos φ < Real.cos θ := cos_ang_lt_cos_step n hn hk0 hk1 hkn1
  have hdenom : 0 < 1 - Real.cos φ := by linarith
  let t : ℝ := (1 - Real.cos θ) / (1 - Real.cos φ)
  have ht0 : 0 < t := div_pos (by linarith) hdenom
  have ht1 : t < 1 := (div_lt_one hdenom).mpr (by linarith)
  have htsin_lt : |t * Real.sin φ| < Real.sin θ := by
    -- Equivalent to t^2 * sin^2 φ < sin^2 θ, i.e., (1 - cos θ)^2 * (1 - cos^2 φ) < (1 - cos φ)^2 * (1 - cos^2 θ)
    -- i.e. (1 - cos θ) * (1 + cos φ) < (1 - cos φ) * (1 + cos θ), i.e., 2 cos φ < 2 cos θ!
    have hsq_lt : (t * Real.sin φ) ^ 2 < Real.sin θ ^ 2 := by
      have h1 : Real.sin φ ^ 2 = (1 - Real.cos φ) * (1 + Real.cos φ) := by
        nlinarith [Real.sin_sq_add_cos_sq φ]
      have h2 : Real.sin θ ^ 2 = (1 - Real.cos θ) * (1 + Real.cos θ) := by
        nlinarith [Real.sin_sq_add_cos_sq θ]
      rw [mul_pow, h1, h2]
      dsimp only [t]
      rw [div_pow, div_mul_eq_mul_div, div_lt_iff₀ (sq_pos_of_pos hdenom)]
      have h1mcθ : 0 < 1 - Real.cos θ := by linarith
      have hdiff : (1 - Real.cos θ) * (1 + Real.cos θ) * (1 - Real.cos φ) ^ 2 -
          (1 - Real.cos θ) ^ 2 * ((1 - Real.cos φ) * (1 + Real.cos φ)) =
          2 * (1 - Real.cos θ) * (1 - Real.cos φ) * (Real.cos θ - Real.cos φ) := by ring
      have hpos : 0 < 2 * (1 - Real.cos θ) * (1 - Real.cos φ) * (Real.cos θ - Real.cos φ) := by
        have : 0 < Real.cos θ - Real.cos φ := by linarith
        positivity
      linarith
    have habs_sq : |t * Real.sin φ| ^ 2 < Real.sin θ ^ 2 := by rwa [sq_abs]
    nlinarith [abs_nonneg (t * Real.sin φ)]
  let s : ℝ := (Real.sin θ + t * Real.sin φ) / (2 * Real.sin θ)
  have hs0 : 0 < s := by
    apply div_pos _ (by linarith)
    linarith [(abs_lt.mp htsin_lt).1]
  have hs1 : s < 1 := by
    rw [div_lt_one (by linarith)]
    linarith [(abs_lt.mp htsin_lt).2]
  have hx0 : regX n 0 = 1 := by simp [regX, ang]
  have hy0 : regY n 0 = 0 := by simp [regY, ang]
  have : Fact (1 < n) := ⟨by omega⟩
  have hx1 : regX n 1 = Real.cos θ := by simp [regX, ang, θ, ZMod.val_one]
  have hy1 : regY n 1 = Real.sin θ := by simp [regY, ang, θ, ZMod.val_one]
  have hxn1 : regX n (-1) = Real.cos θ := by rw [regX, ang_neg_cos, ← regX, hx1]
  have hyn1 : regY n (-1) = -Real.sin θ := by rw [regY, ang_neg_sin, ← regY, hy1]
  refine ⟨t, s, ht0, ht1, hs0, hs1, ?_, ?_⟩
  · rw [hx0, hx1, hxn1]
    change (1 - t) * 1 + t * Real.cos φ = s * Real.cos θ + (1 - s) * Real.cos θ
    dsimp only [t]
    field_simp [hdenom.ne']
    ring
  · rw [hy0, hy1, hyn1]
    change (1 - t) * 0 + t * Real.sin φ = s * Real.sin θ + (1 - s) * (-Real.sin θ)
    dsimp only [s]
    field_simp [hsinθ.ne']
    ring

private noncomputable def prodRotX (m n : ℕ) [NeZero n]
    (σ : Equiv.Perm (Fin m)) (a : Fin m → ZMod n) (ε : Fin m → Bool)
    (r : Fin m) (v : EuclideanSpace ℝ (Fin (2 * m))) : ℝ :=
  let x := v ⟨2 * (σ.symm r).val, by omega⟩
  let y := v ⟨2 * (σ.symm r).val + 1, by omega⟩
  let y' := if ε (σ.symm r) then -y else y
  Real.cos (ang n (a (σ.symm r))) * x - Real.sin (ang n (a (σ.symm r))) * y'

private noncomputable def prodRotY (m n : ℕ) [NeZero n]
    (σ : Equiv.Perm (Fin m)) (a : Fin m → ZMod n) (ε : Fin m → Bool)
    (r : Fin m) (v : EuclideanSpace ℝ (Fin (2 * m))) : ℝ :=
  let x := v ⟨2 * (σ.symm r).val, by omega⟩
  let y := v ⟨2 * (σ.symm r).val + 1, by omega⟩
  let y' := if ε (σ.symm r) then -y else y
  Real.sin (ang n (a (σ.symm r))) * x + Real.cos (ang n (a (σ.symm r))) * y'

private noncomputable def prodInvX (m n : ℕ) [NeZero n]
    (σ : Equiv.Perm (Fin m)) (a : Fin m → ZMod n)
    (r : Fin m) (v : EuclideanSpace ℝ (Fin (2 * m))) : ℝ :=
  let x := v ⟨2 * (σ r).val, by omega⟩
  let y := v ⟨2 * (σ r).val + 1, by omega⟩
  Real.cos (ang n (a r)) * x + Real.sin (ang n (a r)) * y

private noncomputable def prodInvY (m n : ℕ) [NeZero n]
    (σ : Equiv.Perm (Fin m)) (a : Fin m → ZMod n) (ε : Fin m → Bool)
    (r : Fin m) (v : EuclideanSpace ℝ (Fin (2 * m))) : ℝ :=
  let x := v ⟨2 * (σ r).val, by omega⟩
  let y := v ⟨2 * (σ r).val + 1, by omega⟩
  let z := -Real.sin (ang n (a r)) * x + Real.cos (ang n (a r)) * y
  if ε r then -z else z

private noncomputable def prodSymmFun (m n : ℕ) [NeZero n]
    (σ : Equiv.Perm (Fin m)) (a : Fin m → ZMod n) (ε : Fin m → Bool)
    (v : EuclideanSpace ℝ (Fin (2 * m))) : EuclideanSpace ℝ (Fin (2 * m)) :=
  WithLp.equiv 2 (Fin (2 * m) → ℝ) |>.symm fun i =>
    if i.val % 2 = 0 then prodRotX m n σ a ε ⟨i.val / 2, by omega⟩ v
    else prodRotY m n σ a ε ⟨i.val / 2, by omega⟩ v

private noncomputable def prodSymmInv (m n : ℕ) [NeZero n]
    (σ : Equiv.Perm (Fin m)) (a : Fin m → ZMod n) (ε : Fin m → Bool)
    (v : EuclideanSpace ℝ (Fin (2 * m))) : EuclideanSpace ℝ (Fin (2 * m)) :=
  WithLp.equiv 2 (Fin (2 * m) → ℝ) |>.symm fun i =>
    if i.val % 2 = 0 then prodInvX m n σ a ⟨i.val / 2, by omega⟩ v
    else prodInvY m n σ a ε ⟨i.val / 2, by omega⟩ v

private lemma prodSymmFun_even (m n : ℕ) [NeZero n]
    (σ : Equiv.Perm (Fin m)) (a : Fin m → ZMod n) (ε : Fin m → Bool)
    (v : EuclideanSpace ℝ (Fin (2 * m))) (r : Fin m) :
    prodSymmFun m n σ a ε v ⟨2 * r.val, by omega⟩ = prodRotX m n σ a ε r v := by
  have hdiv : (⟨(2 * r.val) / 2, by omega⟩ : Fin m) = r := by ext; dsimp; omega
  change (if (2 * r.val) % 2 = 0 then prodRotX m n σ a ε ⟨(2 * r.val) / 2, by omega⟩ v else _) = _
  rw [if_pos (Nat.mul_mod_right 2 r.val), hdiv]

private lemma prodSymmFun_odd (m n : ℕ) [NeZero n]
    (σ : Equiv.Perm (Fin m)) (a : Fin m → ZMod n) (ε : Fin m → Bool)
    (v : EuclideanSpace ℝ (Fin (2 * m))) (r : Fin m) :
    prodSymmFun m n σ a ε v ⟨2 * r.val + 1, by omega⟩ = prodRotY m n σ a ε r v := by
  have hdiv : (⟨(2 * r.val + 1) / 2, by omega⟩ : Fin m) = r := by ext; dsimp; omega
  have hmod : (2 * r.val + 1) % 2 ≠ 0 := by omega
  change (if (2 * r.val + 1) % 2 = 0 then _ else prodRotY m n σ a ε ⟨(2 * r.val + 1) / 2, by omega⟩ v) = _
  rw [if_neg hmod, hdiv]

private lemma prodSymmInv_even (m n : ℕ) [NeZero n]
    (σ : Equiv.Perm (Fin m)) (a : Fin m → ZMod n) (ε : Fin m → Bool)
    (v : EuclideanSpace ℝ (Fin (2 * m))) (r : Fin m) :
    prodSymmInv m n σ a ε v ⟨2 * r.val, by omega⟩ = prodInvX m n σ a r v := by
  have hdiv : (⟨(2 * r.val) / 2, by omega⟩ : Fin m) = r := by ext; dsimp; omega
  change (if (2 * r.val) % 2 = 0 then prodInvX m n σ a ⟨(2 * r.val) / 2, by omega⟩ v else _) = _
  rw [if_pos (Nat.mul_mod_right 2 r.val), hdiv]

private lemma prodSymmInv_odd (m n : ℕ) [NeZero n]
    (σ : Equiv.Perm (Fin m)) (a : Fin m → ZMod n) (ε : Fin m → Bool)
    (v : EuclideanSpace ℝ (Fin (2 * m))) (r : Fin m) :
    prodSymmInv m n σ a ε v ⟨2 * r.val + 1, by omega⟩ = prodInvY m n σ a ε r v := by
  have hdiv : (⟨(2 * r.val + 1) / 2, by omega⟩ : Fin m) = r := by ext; dsimp; omega
  have hmod : (2 * r.val + 1) % 2 ≠ 0 := by omega
  change (if (2 * r.val + 1) % 2 = 0 then _ else prodInvY m n σ a ε ⟨(2 * r.val + 1) / 2, by omega⟩ v) = _
  rw [if_neg hmod, hdiv]

private lemma sum_fin_two_mul {m : ℕ} (F : Fin (2 * m) → ℝ) :
    ∑ i : Fin (2 * m), F i =
      ∑ r : Fin m, (F ⟨2 * r.val, by omega⟩ + F ⟨2 * r.val + 1, by omega⟩) := by
  let e : Fin m ⊕ Fin m ≃ Fin (2 * m) :=
    { toFun := Sum.elim (fun r => ⟨2 * r.val, by omega⟩) (fun r => ⟨2 * r.val + 1, by omega⟩)
      invFun := fun i => if i.val % 2 = 0 then Sum.inl ⟨i.val / 2, by omega⟩
        else Sum.inr ⟨i.val / 2, by omega⟩
      left_inv := fun s => by
        rcases s with r | r
        · simp
        · simp; ext; dsimp; omega
      right_inv := fun i => by
        by_cases h : i.val % 2 = 0
        · simp [h]; ext; dsimp; omega
        · simp [h]; ext; dsimp; omega }
  rw [← Equiv.sum_comp e F, Fintype.sum_sum_type, ← Finset.sum_add_distrib]
  rfl

private lemma prodSymmFun_left_inv (m n : ℕ) [NeZero n]
    (σ : Equiv.Perm (Fin m)) (a : Fin m → ZMod n) (ε : Fin m → Bool)
    (v : EuclideanSpace ℝ (Fin (2 * m))) :
    prodSymmInv m n σ a ε (prodSymmFun m n σ a ε v) = v := by
  ext i
  let r : Fin m := ⟨i.val / 2, by omega⟩
  by_cases hmod : i.val % 2 = 0
  · have hi : i = ⟨2 * r.val, by omega⟩ := by ext; dsimp [r]; omega
    rw [hi, prodSymmInv_even, prodInvX, prodSymmFun_even, prodSymmFun_odd]
    dsimp only [prodRotX, prodRotY]
    simp only [Equiv.symm_apply_apply]
    cases ε r <;> simp only [Bool.false_eq_true, ↓reduceIte] <;>
      linear_combination v ⟨2 * r.val, by omega⟩ * Real.cos_sq_add_sin_sq (ang n (a r))
  · have hi : i = ⟨2 * r.val + 1, by omega⟩ := by ext; dsimp [r]; omega
    rw [hi, prodSymmInv_odd, prodInvY, prodSymmFun_even, prodSymmFun_odd]
    dsimp only [prodRotX, prodRotY]
    simp only [Equiv.symm_apply_apply]
    cases ε r <;> simp only [Bool.false_eq_true, ↓reduceIte] <;>
      linear_combination v ⟨2 * r.val + 1, by omega⟩ * Real.cos_sq_add_sin_sq (ang n (a r))

private lemma prodSymmFun_right_inv (m n : ℕ) [NeZero n]
    (σ : Equiv.Perm (Fin m)) (a : Fin m → ZMod n) (ε : Fin m → Bool)
    (v : EuclideanSpace ℝ (Fin (2 * m))) :
    prodSymmFun m n σ a ε (prodSymmInv m n σ a ε v) = v := by
  ext i
  let r : Fin m := ⟨i.val / 2, by omega⟩
  by_cases hmod : i.val % 2 = 0
  · have hi : i = ⟨2 * r.val, by omega⟩ := by ext; dsimp [r]; omega
    rw [hi, prodSymmFun_even, prodRotX, prodSymmInv_even, prodSymmInv_odd]
    dsimp only [prodInvX, prodInvY]
    simp only [Equiv.apply_symm_apply]
    cases ε (σ.symm r) <;> simp only [Bool.false_eq_true, ↓reduceIte, neg_neg] <;>
      linear_combination v ⟨2 * r.val, by omega⟩ * Real.cos_sq_add_sin_sq (ang n (a (σ.symm r)))
  · have hi : i = ⟨2 * r.val + 1, by omega⟩ := by ext; dsimp [r]; omega
    rw [hi, prodSymmFun_odd, prodRotY, prodSymmInv_even, prodSymmInv_odd]
    dsimp only [prodInvX, prodInvY]
    simp only [Equiv.apply_symm_apply]
    cases ε (σ.symm r) <;> simp only [Bool.false_eq_true, ↓reduceIte, neg_neg] <;>
      linear_combination v ⟨2 * r.val + 1, by omega⟩ * Real.cos_sq_add_sin_sq (ang n (a (σ.symm r)))

private lemma prodSymmFun_norm (m n : ℕ) [NeZero n]
    (σ : Equiv.Perm (Fin m)) (a : Fin m → ZMod n) (ε : Fin m → Bool)
    (v : EuclideanSpace ℝ (Fin (2 * m))) :
    ‖prodSymmFun m n σ a ε v‖ = ‖v‖ := by
  rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
  congr 1
  rw [sum_fin_two_mul, sum_fin_two_mul, ← Equiv.sum_comp σ.symm
    (fun r : Fin m => ‖v ⟨2 * r.val, by omega⟩‖ ^ 2 + ‖v ⟨2 * r.val + 1, by omega⟩‖ ^ 2)]
  apply Finset.sum_congr rfl
  intro r _
  rw [prodSymmFun_even, prodSymmFun_odd]
  simp only [Real.norm_eq_abs, sq_abs, prodRotX, prodRotY]
  cases ε (σ.symm r) <;> simp only [Bool.false_eq_true, ↓reduceIte] <;>
    linear_combination (v ⟨2 * (σ.symm r).val, by omega⟩ ^ 2 +
      v ⟨2 * (σ.symm r).val + 1, by omega⟩ ^ 2) * Real.cos_sq_add_sin_sq (ang n (a (σ.symm r)))

private noncomputable def prodSymmIso (m n : ℕ) [NeZero n]
    (σ : Equiv.Perm (Fin m)) (a : Fin m → ZMod n) (ε : Fin m → Bool) :
    EuclideanSpace ℝ (Fin (2 * m)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (2 * m)) where
  toFun := prodSymmFun m n σ a ε
  invFun := prodSymmInv m n σ a ε
  left_inv := prodSymmFun_left_inv m n σ a ε
  right_inv := prodSymmFun_right_inv m n σ a ε
  map_add' u v := by
    ext i
    let r : Fin m := ⟨i.val / 2, by omega⟩
    by_cases hmod : i.val % 2 = 0
    · have hi : i = ⟨2 * r.val, by omega⟩ := by ext; dsimp [r]; omega
      rw [hi, PiLp.add_apply, prodSymmFun_even, prodSymmFun_even, prodSymmFun_even]
      simp only [prodRotX, PiLp.add_apply]
      cases ε (σ.symm r) <;> simp <;> ring
    · have hi : i = ⟨2 * r.val + 1, by omega⟩ := by ext; dsimp [r]; omega
      rw [hi, PiLp.add_apply, prodSymmFun_odd, prodSymmFun_odd, prodSymmFun_odd]
      simp only [prodRotY, PiLp.add_apply]
      cases ε (σ.symm r) <;> simp <;> ring
  map_smul' c u := by
    ext i
    let r : Fin m := ⟨i.val / 2, by omega⟩
    by_cases hmod : i.val % 2 = 0
    · have hi : i = ⟨2 * r.val, by omega⟩ := by ext; dsimp [r]; omega
      rw [hi, RingHom.id_apply, PiLp.smul_apply, smul_eq_mul, prodSymmFun_even, prodSymmFun_even]
      simp only [prodRotX, PiLp.smul_apply, smul_eq_mul]
      cases ε (σ.symm r) <;> simp <;> ring
    · have hi : i = ⟨2 * r.val + 1, by omega⟩ := by ext; dsimp [r]; omega
      rw [hi, RingHom.id_apply, PiLp.smul_apply, smul_eq_mul, prodSymmFun_odd, prodSymmFun_odd]
      simp only [prodRotY, PiLp.smul_apply, smul_eq_mul]
      cases ε (σ.symm r) <;> simp <;> ring
  norm_map' := prodSymmFun_norm m n σ a ε

private lemma prodSymmIso_prodPt (m n : ℕ) [NeZero n]
    (σ : Equiv.Perm (Fin m)) (a : Fin m → ZMod n) (ε : Fin m → Bool)
    (f : Fin m → ZMod n) :
    prodSymmIso m n σ a ε (prodPt m n f) =
      prodPt m n (fun r => a (σ.symm r) +
        (if ε (σ.symm r) then -(f (σ.symm r)) else f (σ.symm r))) := by
  ext i
  let r : Fin m := ⟨i.val / 2, by omega⟩
  by_cases hmod : i.val % 2 = 0
  · have hi : i = ⟨2 * r.val, by omega⟩ := by ext; dsimp [r]; omega
    rw [hi, prodPt_even]
    change prodSymmFun m n σ a ε (prodPt m n f) ⟨2 * r.val, by omega⟩ = _
    rw [prodSymmFun_even]
    simp only [prodRotX, prodPt_even, prodPt_odd, regX, regY]
    cases ε (σ.symm r)
    · simp only [Bool.false_eq_true, ↓reduceIte, ang_add_cos, Real.cos_add]
    · simp only [↓reduceIte, ang_add_cos, Real.cos_add, ang_neg_cos, ang_neg_sin, mul_neg, sub_neg_eq_add]
  · have hi : i = ⟨2 * r.val + 1, by omega⟩ := by ext; dsimp [r]; omega
    rw [hi, prodPt_odd]
    change prodSymmFun m n σ a ε (prodPt m n f) ⟨2 * r.val + 1, by omega⟩ = _
    rw [prodSymmFun_odd]
    simp only [prodRotY, prodPt_even, prodPt_odd, regX, regY]
    cases ε (σ.symm r)
    · simp only [Bool.false_eq_true, ↓reduceIte, ang_add_sin, Real.sin_add]
    · simp only [↓reduceIte, ang_add_sin, Real.sin_add, ang_neg_cos, ang_neg_sin, mul_neg]

private lemma prodSymmIso_maps_polytope (m n : ℕ) [NeZero n]
    (σ : Equiv.Perm (Fin m)) (a : Fin m → ZMod n) (ε : Fin m → Bool) :
    (prodSymmIso m n σ a ε).toIsometryEquiv '' polytope (prodV m n) = polytope (prodV m n) := by
  apply linearIsometryEquiv_maps_polytope
  ext x
  constructor
  · rintro ⟨y, hy, rfl⟩
    rcases Finset.mem_image.mp (Finset.mem_coe.mp hy) with ⟨f, _, rfl⟩
    rw [prodSymmIso_prodPt]
    exact Finset.mem_coe.mpr (Finset.mem_image_of_mem _ (Finset.mem_univ _))
  · intro hx
    rcases Finset.mem_image.mp (Finset.mem_coe.mp hx) with ⟨g, _, rfl⟩
    let f : Fin m → ZMod n := fun r =>
      if ε r then -(g (σ r) - a r) else g (σ r) - a r
    refine ⟨prodPt m n f, Finset.mem_coe.mpr (Finset.mem_image_of_mem _ (Finset.mem_univ f)), ?_⟩
    rw [prodSymmIso_prodPt]
    congr 1
    funext r
    simp only [f, Equiv.apply_symm_apply]
    cases ε (σ.symm r) <;> simp

private lemma prodV_isVertexTransitive (m n : ℕ) [NeZero n] : IsVertexTransitive (prodV m n) := by
  intro u hu v hv
  rw [prodV_vertices] at hu hv
  rcases Finset.mem_image.mp (Finset.mem_coe.mp hu) with ⟨f, _, rfl⟩
  rcases Finset.mem_image.mp (Finset.mem_coe.mp hv) with ⟨g, _, rfl⟩
  refine ⟨(prodSymmIso m n 1 (fun r => g r - f r) (fun _ => false)).toIsometryEquiv,
    prodSymmIso_maps_polytope m n 1 _ _, ?_⟩
  change prodSymmIso m n 1 (fun r => g r - f r) (fun _ => false) (prodPt m n f) = prodPt m n g
  rw [prodSymmIso_prodPt]
  congr 1; funext r; change (g r - f r) + (if false = true then _ else f r) = g r; simp

private lemma prodV_isEdge_only_if (m n : ℕ) [NeZero n] (hn : 3 ≤ n) {f g : Fin m → ZMod n}
    (he : IsEdge (prodV m n) (prodPt m n f) (prodPt m n g)) :
    ∃ r₀ : Fin m, (∀ r, r ≠ r₀ → f r = g r) ∧ (g r₀ = f r₀ + 1 ∨ g r₀ = f r₀ - 1) := by
  rcases he with ⟨hne, _, _, ℓ, c, hle, hface⟩
  have hfg : f ≠ g := fun h => hne (by subst h; rfl)
  have hex : ∃ r₀ : Fin m, f r₀ ≠ g r₀ := by
    by_contra hall; push Not at hall; exact hfg (funext hall)
  rcases hex with ⟨r₀, hr₀⟩
  have hlu : ℓ (prodPt m n f) = c := by
    have hm : prodPt m n f ∈ segment ℝ (prodPt m n f) (prodPt m n g) := left_mem_segment ℝ _ _
    rw [← hface] at hm; exact hm.2
  have hlv : ℓ (prodPt m n g) = c := by
    have hm : prodPt m n g ∈ segment ℝ (prodPt m n f) (prodPt m n g) := right_mem_segment ℝ _ _
    rw [← hface] at hm; exact hm.2
  -- First show f and g agree on all r ≠ r₀
  have huniq : ∀ r, r ≠ r₀ → f r = g r := by
    intro r₁ hr10
    by_contra hr1
    let f' : Fin m → ZMod n := Function.update f r₀ (g r₀)
    let g' : Fin m → ZMod n := Function.update g r₀ (f r₀)
    have hsum : prodPt m n f' + prodPt m n g' = prodPt m n f + prodPt m n g := by
      ext i
      let r : Fin m := ⟨i.val / 2, by omega⟩
      by_cases hrr0 : r = r₀
      · by_cases hm : i.val % 2 = 0
        · have hi : i = ⟨2 * r₀.val, by omega⟩ := by apply Fin.ext; have := congrArg Fin.val hrr0; dsimp [r] at this ⊢; omega
          rw [hi]; simp [PiLp.add_apply, prodPt_even, f', g']; ring
        · have hi : i = ⟨2 * r₀.val + 1, by omega⟩ := by apply Fin.ext; have := congrArg Fin.val hrr0; dsimp [r] at this ⊢; omega
          rw [hi]; simp [PiLp.add_apply, prodPt_odd, f', g']; ring
      · by_cases hm : i.val % 2 = 0
        · have hi : i = ⟨2 * r.val, by omega⟩ := by ext; dsimp [r]; omega
          rw [hi]; simp [PiLp.add_apply, prodPt_even, f', g', Function.update_of_ne hrr0]
        · have hi : i = ⟨2 * r.val + 1, by omega⟩ := by ext; dsimp [r]; omega
          rw [hi]; simp [PiLp.add_apply, prodPt_odd, f', g', Function.update_of_ne hrr0]
    have hf'mem : prodPt m n f' ∈ polytope (prodV m n) :=
      subset_convexHull ℝ _ (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ (Finset.mem_univ f')))
    have hg'mem : prodPt m n g' ∈ polytope (prodV m n) :=
      subset_convexHull ℝ _ (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ (Finset.mem_univ g')))
    have hsum_l : ℓ (prodPt m n f') + ℓ (prodPt m n g') = c + c := by
      rw [← map_add, hsum, map_add, hlu, hlv]
    have hlf' : ℓ (prodPt m n f') = c := by linarith [hle _ hf'mem, hle _ hg'mem]
    have hseg : prodPt m n f' ∈ segment ℝ (prodPt m n f) (prodPt m n g) := by
      rw [← hface]; exact ⟨hf'mem, hlf'⟩
    rcases hseg with ⟨a, b, ha, hb, hab, hcomb⟩
    -- At block r₀, f' r₀ = g r₀ ≠ f r₀ forces a = 0, b = 1; at block r₁, f' r₁ = f r₁ = g r₁, contradiction!
    have hcomb_x0 := congrArg (fun v : EuclideanSpace ℝ (Fin (2 * m)) => v ⟨2 * r₀.val, by omega⟩) hcomb
    have hcomb_y0 := congrArg (fun v : EuclideanSpace ℝ (Fin (2 * m)) => v ⟨2 * r₀.val + 1, by omega⟩) hcomb
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, prodPt_even, prodPt_odd,
      f', Function.update_self] at hcomb_x0 hcomb_y0
    have hax : a * (regX n (f r₀) - regX n (g r₀)) = 0 := by linear_combination hcomb_x0 - regX n (g r₀) * hab
    have hay : a * (regY n (f r₀) - regY n (g r₀)) = 0 := by linear_combination hcomb_y0 - regY n (g r₀) * hab
    have ha0 : a = 0 := by
      by_contra ha_ne
      have hx_eq : regX n (f r₀) = regX n (g r₀) := sub_eq_zero.mp ((mul_eq_zero.mp hax).resolve_left ha_ne)
      have hy_eq : regY n (f r₀) = regY n (g r₀) := sub_eq_zero.mp ((mul_eq_zero.mp hay).resolve_left ha_ne)
      have hdot : Real.cos (ang n (g r₀ - f r₀)) = 1 := by
        rw [← reg_dot, ← hx_eq, ← hy_eq, regX, regY, ← sq, ← sq]; exact Real.cos_sq_add_sin_sq _
      linarith [cos_ang_lt_one n (sub_ne_zero.mpr (Ne.symm hr₀))]
    have hb1 : b = 1 := by linarith
    have hf'g : prodPt m n f' = prodPt m n g := by rw [← hcomb, ha0, hb1, zero_smul, one_smul, zero_add]
    have := congrFun (prodPt_injective m n hf'g) r₁
    simp [f', Function.update_of_ne hr10] at this
    exact hr1 this
  -- Now show g r₀ = f r₀ + 1 ∨ g r₀ = f r₀ - 1 using reg_chord_interior
  refine ⟨r₀, huniq, ?_⟩
  by_contra hnot
  push Not at hnot
  let k : ZMod n := g r₀ - f r₀
  have hk0 : k ≠ 0 := sub_ne_zero.mpr (Ne.symm hr₀)
  have hk1 : k ≠ 1 := fun h => hnot.1 (by dsimp [k] at h; rw [add_comm]; exact eq_add_of_sub_eq h)
  have hkn1 : k ≠ -1 := fun h => hnot.2 (by dsimp [k] at h; rw [sub_eq_add_neg, add_comm]; exact eq_add_of_sub_eq h)
  rcases reg_chord_interior n hn hk0 hk1 hkn1 with ⟨t, s, ht0, ht1, hs0, hs1, hrx, hry⟩
  -- Transport back by rotation by f r₀!
  let u1 : Fin m → ZMod n := Function.update f r₀ (f r₀ + 1)
  let u2 : Fin m → ZMod n := Function.update f r₀ (f r₀ - 1)
  have hcomb_eq : (1 - t) • prodPt m n f + t • prodPt m n g =
      s • prodPt m n u1 + (1 - s) • prodPt m n u2 := by
    let rot := prodSymmIso m n 1 f (fun _ => false)
    have hone : ∀ r : Fin m, (1 : Equiv.Perm (Fin m)).symm r = r := fun _ => rfl
    have hrot_0 : rot (prodPt m n 0) = prodPt m n f := by
      dsimp only [rot]; rw [prodSymmIso_prodPt]; congr 1; funext r; simp [hone]
    have hrot_k : rot (prodPt m n (Function.update 0 r₀ k)) = prodPt m n g := by
      dsimp only [rot]; rw [prodSymmIso_prodPt]; congr 1; funext r
      simp only [hone, Bool.false_eq_true, ↓reduceIte]
      by_cases hr : r = r₀
      · subst hr; simp [k]
      · simp [hr, huniq r hr]
    have hrot_1 : rot (prodPt m n (Function.update 0 r₀ 1)) = prodPt m n u1 := by
      dsimp only [rot]; rw [prodSymmIso_prodPt]; congr 1; funext r
      simp only [hone, Bool.false_eq_true, ↓reduceIte]
      by_cases hr : r = r₀
      · subst hr; simp [u1]
      · simp [u1, hr]
    have hrot_n1 : rot (prodPt m n (Function.update 0 r₀ (-1))) = prodPt m n u2 := by
      dsimp only [rot]; rw [prodSymmIso_prodPt]; congr 1; funext r
      simp only [hone, Bool.false_eq_true, ↓reduceIte]
      by_cases hr : r = r₀
      · subst hr; simp [u2, sub_eq_add_neg]
      · simp [u2, hr]
    rw [← hrot_0, ← hrot_k, ← hrot_1, ← hrot_n1, ← map_smul, ← map_smul, ← map_add,
      ← map_smul, ← map_smul, ← map_add]
    congr 1
    ext i
    let r : Fin m := ⟨i.val / 2, by omega⟩
    by_cases hrr0 : r = r₀
    · by_cases hm : i.val % 2 = 0
      · have hi : i = ⟨2 * r₀.val, by omega⟩ := by apply Fin.ext; have := congrArg Fin.val hrr0; dsimp [r] at this ⊢; omega
        rw [hi]; simpa [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, prodPt_even] using hrx
      · have hi : i = ⟨2 * r₀.val + 1, by omega⟩ := by apply Fin.ext; have := congrArg Fin.val hrr0; dsimp [r] at this ⊢; omega
        rw [hi]; simpa [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, prodPt_odd] using hry
    · by_cases hm : i.val % 2 = 0
      · have hi : i = ⟨2 * r.val, by omega⟩ := by ext; dsimp [r]; omega
        rw [hi]; simp [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, prodPt_even,
          Function.update_of_ne hrr0]; ring
      · have hi : i = ⟨2 * r.val + 1, by omega⟩ := by ext; dsimp [r]; omega
        rw [hi]; simp [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, prodPt_odd,
          Function.update_of_ne hrr0]; ring
  have hu1_mem : prodPt m n u1 ∈ polytope (prodV m n) :=
    subset_convexHull ℝ _ (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ (Finset.mem_univ u1)))
  have hu2_mem : prodPt m n u2 ∈ polytope (prodV m n) :=
    subset_convexHull ℝ _ (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ (Finset.mem_univ u2)))
  have hl_eq : s * ℓ (prodPt m n u1) + (1 - s) * ℓ (prodPt m n u2) = c := by
    have h1 := congrArg ℓ hcomb_eq
    simp only [map_add, map_smul, smul_eq_mul, hlu, hlv] at h1
    linarith
  have hlu1 : ℓ (prodPt m n u1) = c := by
    nlinarith [hle _ hu1_mem, hle _ hu2_mem]
  have hu1_seg : prodPt m n u1 ∈ segment ℝ (prodPt m n f) (prodPt m n g) := by
    rw [← hface]; exact ⟨hu1_mem, hlu1⟩
  have hu1_ext : prodPt m n u1 ∈ Set.extremePoints ℝ (polytope (prodV m n)) := by
    change prodPt m n u1 ∈ vertices (prodV m n)
    rw [prodV_vertices]
    exact Finset.mem_coe.mpr (Finset.mem_image_of_mem _ (Finset.mem_univ u1))
  have hu1_ne_f : prodPt m n u1 ≠ prodPt m n f := by
    intro h
    have := congrFun (prodPt_injective m n h) r₀
    simp [u1] at this
    have hfact : Fact (1 < n) := ⟨by omega⟩
    exact (by intro h1; have h0 := congrArg ZMod.val h1; simp [ZMod.val_one] at h0 : (1 : ZMod n) ≠ 0) this
  have hu1_ne_g : prodPt m n u1 ≠ prodPt m n g := by
    intro h
    have := congrFun (prodPt_injective m n h) r₀
    simp [u1] at this
    exact hnot.1 this.symm
  rcases hu1_seg with ⟨a, b, ha, hb, hab, hcomb⟩
  have ha_pos : 0 < a := by
    by_contra h0; have ha0 : a = 0 := by linarith
    have hb1 : b = 1 := by linarith
    rw [ha0, hb1, zero_smul, one_smul, zero_add] at hcomb
    exact hu1_ne_g hcomb.symm
  have hb_pos : 0 < b := by
    by_contra h0; have hb0 : b = 0 := by linarith
    have ha1 : a = 1 := by linarith
    rw [ha1, hb0, one_smul, zero_smul, add_zero] at hcomb
    exact hu1_ne_f hcomb.symm
  have hmem_open : prodPt m n u1 ∈ openSegment ℝ (prodPt m n f) (prodPt m n g) :=
    ⟨a, b, ha_pos, hb_pos, hab, hcomb⟩
  have hf_mem : prodPt m n f ∈ polytope (prodV m n) :=
    subset_convexHull ℝ _ (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ (Finset.mem_univ f)))
  have hg_mem : prodPt m n g ∈ polytope (prodV m n) :=
    subset_convexHull ℝ _ (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ (Finset.mem_univ g)))
  exact hu1_ne_f (hu1_ext.2 hf_mem hg_mem hmem_open).symm

private lemma prodV_isEdgeTransitive (m n : ℕ) [NeZero n] (hn : 3 ≤ n) : IsEdgeTransitive (prodV m n) := by
  intro u₁ v₁ u₂ v₂ he1 he2
  have hu1 : u₁ ∈ prodV m n := Finset.mem_coe.mp (by rw [← prodV_vertices]; exact he1.2.1)
  have hv1 : v₁ ∈ prodV m n := Finset.mem_coe.mp (by rw [← prodV_vertices]; exact he1.2.2.1)
  have hu2 : u₂ ∈ prodV m n := Finset.mem_coe.mp (by rw [← prodV_vertices]; exact he2.2.1)
  have hv2 : v₂ ∈ prodV m n := Finset.mem_coe.mp (by rw [← prodV_vertices]; exact he2.2.2.1)
  rcases Finset.mem_image.mp hu1 with ⟨f₁, _, rfl⟩
  rcases Finset.mem_image.mp hv1 with ⟨g₁, _, rfl⟩
  rcases Finset.mem_image.mp hu2 with ⟨f₂, _, rfl⟩
  rcases Finset.mem_image.mp hv2 with ⟨g₂, _, rfl⟩
  rcases prodV_isEdge_only_if m n hn he1 with ⟨r₁, hr1_eq, hr1_adj⟩
  rcases prodV_isEdge_only_if m n hn he2 with ⟨r₂, hr2_eq, hr2_adj⟩
  -- Build symmetry mapping (f₁, g₁) to (f₂, g₂):
  -- Step 1: translate f₁ to 0 (and reflect block r₁ if g₁ r₁ = f₁ r₁ - 1)
  let e1 : EuclideanSpace ℝ (Fin (2 * m)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (2 * m)) :=
    prodSymmIso m n 1 (fun r => -f₁ r) (fun _ => false)
  let eps1 : Fin m → Bool := fun r => if r = r₁ then decide (g₁ r₁ ≠ f₁ r₁ + 1) else false
  let e2 : EuclideanSpace ℝ (Fin (2 * m)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (2 * m)) :=
    prodSymmIso m n (Equiv.swap r₁ r₂) 0 eps1
  let eps2 : Fin m → Bool := fun r => if r = r₂ then decide (g₂ r₂ ≠ f₂ r₂ + 1) else false
  let e3 : EuclideanSpace ℝ (Fin (2 * m)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (2 * m)) :=
    prodSymmIso m n 1 f₂ eps2
  let e : EuclideanSpace ℝ (Fin (2 * m)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (2 * m)) :=
    e1.trans (e2.trans e3)
  have hmaps : e.toIsometryEquiv '' polytope (prodV m n) = polytope (prodV m n) := by
    change (e3.toIsometryEquiv ∘ e2.toIsometryEquiv ∘ e1.toIsometryEquiv) '' polytope (prodV m n) = _
    rw [Set.image_comp, Set.image_comp, prodSymmIso_maps_polytope, prodSymmIso_maps_polytope,
      prodSymmIso_maps_polytope]
  have hone : ∀ r : Fin m, (1 : Equiv.Perm (Fin m)).symm r = r := fun _ => rfl
  have hf1_map : e (prodPt m n f₁) = prodPt m n f₂ := by
    change e3 (e2 (e1 (prodPt m n f₁))) = prodPt m n f₂
    rw [prodSymmIso_prodPt, prodSymmIso_prodPt, prodSymmIso_prodPt]
    congr 1; funext r
    simp only [hone, Bool.false_eq_true, ↓reduceIte, neg_add_cancel, Pi.zero_apply, zero_add]
    cases eps1 ((Equiv.swap r₁ r₂).symm r) <;> cases eps2 r <;> simp
  have hg1_map : e (prodPt m n g₁) = prodPt m n g₂ := by
    change e3 (e2 (e1 (prodPt m n g₁))) = prodPt m n g₂
    rw [prodSymmIso_prodPt, prodSymmIso_prodPt, prodSymmIso_prodPt]
    congr 1; funext r
    simp only [hone, Bool.false_eq_true, ↓reduceIte, Pi.zero_apply, zero_add]
    by_cases hr : r = r₂
    · subst hr
      simp only [Equiv.symm_swap, Equiv.swap_apply_right, eps1, eps2, ↓reduceIte]
      by_cases h1' : g₁ r₁ = f₁ r₁ + 1 <;> by_cases h2' : g₂ r = f₂ r + 1
      · simp only [h1', h2', ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true, ↓reduceIte]
        ring
      · have h2 : g₂ r = f₂ r - 1 := hr2_adj.resolve_left h2'
        simp only [h1', h2', ne_eq, not_true_eq_false, not_false_eq_true, decide_false,
          decide_true, Bool.false_eq_true, ↓reduceIte]
        rw [h2]; ring
      · have h1 : g₁ r₁ = f₁ r₁ - 1 := hr1_adj.resolve_left h1'
        simp only [h1', h2', ne_eq, not_true_eq_false, not_false_eq_true, decide_false,
          decide_true, Bool.false_eq_true, ↓reduceIte]
        rw [h1]; ring
      · have h1 : g₁ r₁ = f₁ r₁ - 1 := hr1_adj.resolve_left h1'
        have h2 : g₂ r = f₂ r - 1 := hr2_adj.resolve_left h2'
        simp only [h1', h2', ne_eq, not_false_eq_true, decide_true, ↓reduceIte]
        rw [h1, h2]; ring
    · have hsw : Equiv.swap r₁ r₂ r ≠ r₁ := by
        intro h; exact hr ((Equiv.swap r₁ r₂).injective (h.trans (Equiv.swap_apply_right r₁ r₂).symm))
      simp only [Equiv.symm_swap, eps1, eps2, hr, hsw, ↓reduceIte, Bool.false_eq_true]
      rw [← hr1_eq _ hsw, neg_add_cancel, add_zero, hr2_eq r hr]
  refine ⟨e.toIsometryEquiv, hmaps, ?_⟩
  change ({e (prodPt m n f₁), e (prodPt m n g₁)} : Set _) = {prodPt m n f₂, prodPt m n g₂}
  rw [hf1_map, hg1_map]

private lemma part2 :
    ∀ m : ℕ, 1 ≤ m → ∀ N : ℕ,
      ∃ V : Finset (EuclideanSpace ℝ (Fin (2 * m))),
        IsFullDim V ∧ IsVertexTransitive V ∧ IsEdgeTransitive V ∧
        N ≤ (vertices V).ncard := by
  intro m hm N
  let n : ℕ := max N 3
  have hn3 : 3 ≤ n := le_max_right N 3
  have hnN : N ≤ n := le_max_left N 3
  have : NeZero n := ⟨by omega⟩
  refine ⟨prodV m n, prodV_isFullDim m n hn3, prodV_isVertexTransitive m n,
    prodV_isEdgeTransitive m n hn3, ?_⟩
  rw [prodV_ncard m n]
  calc
    N ≤ n := hnN
    _ = n ^ 1 := (pow_one n).symm
    _ ≤ n ^ m := Nat.pow_le_pow_right (by omega) hm

private theorem main_proof :
    (∀ d : ℕ, 2 ≤ d →
      ∃ F : Fin ((d + 1) / 2) → Finset (EuclideanSpace ℝ (Fin d)),
        (∀ i, IsFullDim (F i) ∧ IsVertexTransitive (F i) ∧ IsEdgeTransitive (F i)) ∧
        Function.Injective (fun i => (vertices (F i)).ncard)) ∧
    (∀ m : ℕ, 1 ≤ m → ∀ N : ℕ,
      ∃ V : Finset (EuclideanSpace ℝ (Fin (2 * m))),
        IsFullDim V ∧ IsVertexTransitive V ∧ IsEdgeTransitive V ∧
        N ≤ (vertices V).ncard) :=
  ⟨part1, part2⟩

end OMA.P_mo_307165

theorem OMA.solution : type_of% @OMA.S_mo_307165.main := OMA.P_mo_307165.main_proof
