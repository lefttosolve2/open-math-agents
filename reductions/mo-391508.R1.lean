import OMAStatements.S_mo_391508

-- Credit: @para1lel
-- Original spherical triangulation formalization: @Toolbloxindex.

namespace OMA.R_mo_391508_R1

open Set OMA.S_mo_391508
open InnerProductGeometry

private theorem dilate_sphere {d R : ℝ} (hd : 0 < d) (x : Point) :
    d • x ∈ Metric.sphere (0 : Point) (d * R) ↔ x ∈ Metric.sphere (0 : Point) R := by
  simp only [mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs, abs_of_pos hd]
  exact mul_right_inj' hd.ne'

private theorem dilate_face {d R : ℝ} (hd : 0 < d) (f : Finset Point) :
    let e := LinearEquiv.smulOfNeZero ℝ Point d hd.ne'
    sphericalFace (d * R) (f.map e.toEquiv.toEmbedding) = e '' sphericalFace R f := by
  intro e
  rw [Set.ext_iff]
  intro z
  obtain ⟨x, rfl⟩ := e.surjective z
  rw [e.injective.mem_set_image]
  have hh : convexHull ℝ (↑(f.map e.toEquiv.toEmbedding) : Set Point) =
      e '' convexHull ℝ (f : Set Point) := by
    rw [Finset.coe_map]
    exact (e.toLinearMap.image_convexHull _).symm
  change (e x ∈ Metric.sphere 0 (d * R) ∧ _) ↔ (x ∈ Metric.sphere 0 R ∧ _)
  rw [show e x = d • x from rfl, dilate_sphere hd]
  apply and_congr_right
  intro _
  constructor
  · rintro ⟨t, ht, z, hz, heq⟩
    rw [hh] at hz
    obtain ⟨y, hy, rfl⟩ := hz
    refine ⟨t, ht, y, hy, e.injective ?_⟩
    rw [map_smul]
    exact heq
  · rintro ⟨t, ht, y, hy, rfl⟩
    refine ⟨t, ht, e y, ?_, ?_⟩
    · rw [hh]
      exact mem_image_of_mem e hy
    · exact (map_smul e t y).symm

private theorem dilate_triangulation {d R : ℝ} (hd : 0 < d) {faces : Finset (Finset Point)}
    (hfaces : IsSphericalTriangulation R faces) :
    let e := LinearEquiv.smulOfNeZero ℝ Point d hd.ne'
    IsSphericalTriangulation (d * R) (faces.map (Finset.mapEmbedding e.toEquiv.toEmbedding).toEmbedding) := by
  classical
  intro e
  let E := (Finset.mapEmbedding e.toEquiv.toEmbedding).toEmbedding
  have he (f : Finset Point) : E f = f.map e.toEquiv.toEmbedding := rfl
  have hface (f : Finset Point) : sphericalFace (d * R) (E f) = e '' sphericalFace R f :=
    dilate_face hd f
  refine ⟨?_, ?_, ?_⟩
  · intro g hg
    obtain ⟨f, hf, rfl⟩ := Finset.mem_map.mp hg
    obtain ⟨hcard, hs, hli⟩ := hfaces.1 f hf
    refine ⟨by simpa [he] using hcard, ?_, ?_⟩
    · intro y hy
      obtain ⟨x, hx, rfl⟩ := Finset.mem_map.mp hy
      exact (dilate_sphere hd x).mpr (hs hx)
    · let q (x : (↑(E f) : Set Point)) : (↑f : Set Point) :=
        ⟨e.symm x, by
          obtain ⟨y, hy, heq⟩ := Finset.mem_map.mp x.2
          have heq' : e y = (x : Point) := heq
          rw [← heq', e.symm_apply_apply]
          exact hy⟩
      have hq : Function.Injective q := fun x y h =>
        Subtype.ext (e.symm.injective (congrArg Subtype.val h))
      have hmap := hli.map' e.toLinearMap (LinearMap.ker_eq_bot.mpr e.injective)
      have hcomp : (e.toLinearMap ∘ (fun v : (↑f : Set Point) => (v : Point))) ∘ q =
          (fun v : (↑(E f) : Set Point) => (v : Point)) := by
        funext v
        exact e.apply_symm_apply (v : Point)
      simpa only [hcomp] using hmap.comp q hq
  · ext z
    obtain ⟨x, rfl⟩ := e.surjective z
    change (e x ∈ ⋃ f ∈ faces.map E, sphericalFace (d * R) f) ↔ _
    rw [show e x = d • x from rfl, dilate_sphere hd, ← hfaces.2.1]
    simp only [Set.mem_iUnion]
    constructor
    · rintro ⟨g, hg, hx⟩
      obtain ⟨f, hf, rfl⟩ := Finset.mem_map.mp hg
      rw [hface f] at hx
      exact ⟨f, hf, (e.injective.mem_set_image).mp hx⟩
    · rintro ⟨f, hf, hx⟩
      refine ⟨E f, Finset.mem_map.mpr ⟨f, hf, rfl⟩, ?_⟩
      rw [hface f]
      exact mem_image_of_mem e hx
  · intro u hu v hv
    obtain ⟨f, hf, rfl⟩ := Finset.mem_map.mp hu
    obtain ⟨g, hg, rfl⟩ := Finset.mem_map.mp hv
    have hinter : E f ∩ E g = E (f ∩ g) := (Finset.map_inter f g).symm
    rw [hinter, hface, hface, hface, ← image_inter e.injective, hfaces.2.2 f hf g hg]

private theorem dilate_outliers {d R ε s : ℝ} (hd : 0 < d) (faces : Finset (Finset Point)) :
    let e := LinearEquiv.smulOfNeZero ℝ Point d hd.ne'
    let E := (Finset.mapEmbedding e.toEquiv.toEmbedding).toEmbedding
    outlierEdges (d * R) ε (d * s) (faces.map E) = (outlierEdges R ε s faces).map E := by
  classical
  intro e E
  have he (f : Finset Point) : E f = f.map e.toEquiv.toEmbedding := rfl
  have hedges : edges (faces.map E) = (edges faces).map E := by
    ext g
    simp only [edges, Finset.mem_biUnion, Finset.mem_map]
    constructor
    · rintro ⟨_, ⟨f, hf, rfl⟩, hg⟩
      rw [he, Finset.powersetCard_map] at hg
      obtain ⟨a, ha, rfl⟩ := Finset.mem_map.mp hg
      exact ⟨a, ⟨f, hf, ha⟩, rfl⟩
    · rintro ⟨a, ⟨f, hf, ha⟩, rfl⟩
      refine ⟨E f, ⟨f, hf, rfl⟩, ?_⟩
      rw [he, Finset.powersetCard_map]
      exact Finset.mem_map.mpr ⟨a, ha, rfl⟩
  have hangle (x y : Point) : arcLength (d * R) (e x) (e y) = d * arcLength R x y := by
    change (d * R) * angle (d • x) (d • y) = d * (R * angle x y)
    rw [angle_smul_left_of_pos _ _ hd, angle_smul_right_of_pos _ _ hd, mul_assoc]
  have htest (x y : Point) :
      (arcLength (d * R) (e x) (e y) > (1 + ε) * (d * s) ∨
        arcLength (d * R) (e x) (e y) < (1 - ε) * (d * s)) ↔
      (arcLength R x y > (1 + ε) * s ∨ arcLength R x y < (1 - ε) * s) := by
    rw [hangle, mul_left_comm (1 + ε), mul_left_comm (1 - ε)]
    exact or_congr (mul_lt_mul_iff_of_pos_left hd) (mul_lt_mul_iff_of_pos_left hd)
  ext g
  simp only [outlierEdges, hedges, Finset.mem_filter, Finset.mem_map]
  constructor
  · rintro ⟨⟨f, hf, rfl⟩, x, hx, y, hy, hne, ht⟩
    obtain ⟨a, ha, rfl⟩ := Finset.mem_map.mp hx
    obtain ⟨b, hb, rfl⟩ := Finset.mem_map.mp hy
    exact ⟨f, ⟨hf, a, ha, b, hb, fun hab => hne (congrArg e hab), (htest a b).mp ht⟩, rfl⟩
  · rintro ⟨f, ⟨hf, x, hx, y, hy, hne, ht⟩, rfl⟩
    exact ⟨⟨f, hf, rfl⟩, e x, Finset.mem_map.mpr ⟨x, hx, rfl⟩,
      e y, Finset.mem_map.mpr ⟨y, hy, rfl⟩, fun h => hne (e.injective h), (htest x y).mpr ht⟩

private theorem reference_mul (d R : ℝ) (n : ℕ) (hn : 20 < n) :
    referenceLength (d * R) n hn = d * referenceLength R n hn := by
  simp only [referenceLength, mul_assoc]

/-- Only unit-sphere triangulations need to be considered. -/
def H1 : Prop := ∃ δ c : ℝ, 0 < δ ∧ 0 < c ∧
  ∀ (n : ℕ) (hn : 20 < n) (faces : Finset (Finset Point)),
    faces.card = n → IsSphericalTriangulation 1 faces →
      c * Real.sqrt (n : ℝ) ≤ (outlierEdges 1 δ (referenceLength 1 n hn) faces).card

def H2 : Prop := ∀ (R : ℝ), 0 < R → ∀ (n : ℕ) (hn : 20 < n) (faces : Finset (Finset Point)),
  IsSphericalTriangulation R faces → ∃ F : Finset (Finset Point),
    F.card = faces.card ∧ IsSphericalTriangulation 1 F ∧
      ∀ δ, (outlierEdges 1 δ (referenceLength 1 n hn) F).card =
        (outlierEdges R δ (referenceLength R n hn) faces).card

theorem normalize_triangulation : H2 := by
  intro R hR n hn faces hfaces
  let d := R⁻¹
  have hd : 0 < d := inv_pos.mpr hR
  have hdR : d * R = 1 := inv_mul_cancel₀ hR.ne'
  let e := LinearEquiv.smulOfNeZero ℝ Point d hd.ne'
  let E := (Finset.mapEmbedding e.toEquiv.toEmbedding).toEmbedding
  refine ⟨faces.map E, Finset.card_map _, ?_, fun δ => ?_⟩
  · have h := dilate_triangulation hd hfaces
    change IsSphericalTriangulation (d * R) (faces.map E) at h
    simpa only [hdR] using h
  · have h := congrArg Finset.card (dilate_outliers (R := R) (ε := δ)
      (s := referenceLength R n hn) hd faces)
    change (outlierEdges (d * R) δ (d * referenceLength R n hn) (faces.map E)).card =
      ((outlierEdges R δ (referenceLength R n hn) faces).map E).card at h
    simpa only [← reference_mul, hdR, Finset.card_map] using h

theorem main : H1 → H2 → type_of% @OMA.S_mo_391508.main := by
  rintro ⟨δ, c, hδ, hc, hbound⟩ hnorm
  let ε := min δ c
  refine ⟨ε, lt_min hδ hc, fun n hn R hR faces ⟨hcard, hf⟩ => ?_⟩
  obtain ⟨F, hFcard, hF, hcount⟩ := hnorm R hR n hn faces hf
  have hs : 0 ≤ referenceLength 1 n hn := mul_nonneg zero_le_one (Real.arccos_nonneg _)
  have hmono : outlierEdges 1 δ (referenceLength 1 n hn) F ⊆
      outlierEdges 1 ε (referenceLength 1 n hn) F := by
    intro e he
    simp only [outlierEdges, Finset.mem_filter] at he ⊢
    obtain ⟨he, x, hx, y, hy, hnxy, hxy⟩ := he
    refine ⟨he, x, hx, y, hy, hnxy, ?_⟩
    have hh : ε ≤ δ := min_le_left _ _
    exact hxy.imp
      (fun h => (mul_le_mul_of_nonneg_right (by linarith) hs).trans_lt h)
      (fun h => h.trans_le (mul_le_mul_of_nonneg_right (by linarith) hs))
  rw [← hcount ε]
  exact (mul_le_mul_of_nonneg_right (min_le_right δ c) (Real.sqrt_nonneg _)).trans
    ((hbound n hn F (hFcard.trans hcard) hF).trans (by exact_mod_cast Finset.card_le_card hmono))

theorem unit_sphere_criterion : (type_of% @OMA.S_mo_391508.main) ↔ H1 := by
  refine ⟨?_, fun h => main h normalize_triangulation⟩
  rintro ⟨ε, hε, h⟩
  exact ⟨ε, ε, hε, hε, fun n hn faces hcard hf => h n hn 1 zero_lt_one faces ⟨hcard, hf⟩⟩

end OMA.R_mo_391508_R1
