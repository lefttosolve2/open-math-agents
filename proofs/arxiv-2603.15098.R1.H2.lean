import OMAReductions.R_arxiv_2603_15098_R1
import Mathlib

/- Adapted from OpenAI, openai/math, Apache-2.0, commit
3344da59991ed94f9ba711217b29c1d760badfa6. Ported to the OMA sphere charts. -/
noncomputable section
open Set Filter Topology Classical
open scoped OnePoint
namespace OMA.S_arxiv_2603_15098
@[simp] lemma q1 : sphereInv ∞ = ((0 : ℂ) : Sphere) := rfl
@[simp] lemma q2 (z : ℂ) : finiteCoord (z : Sphere) = z := rfl

namespace CannonMobius
def inv (p : Sphere) : Sphere :=
  p.elim ((0:ℂ):Sphere) (fun z => if z=0 then ∞ else (z⁻¹:ℂ)) 

@[simp] lemma q3 : inv ∞ = ((0 : ℂ) : Sphere) := rfl
lemma q4 {z : ℂ} (hz : z ≠ 0) : inv (z:Sphere)=(z⁻¹:ℂ) := by simp [inv,hz] 

@[simp] lemma inv_zero : inv ((0:ℂ):Sphere)=∞ := by simp [inv] 

lemma q5 : Continuous inv := by
  rw [OnePoint.continuous_iff]
  constructor
  · have ht : Tendsto (fun z : ℂ => ((z⁻¹:ℂ):Sphere)) (coclosedCompact ℂ)
        (𝓝 ((0:ℂ):Sphere)) := by
      apply OnePoint.continuous_coe.continuousAt.tendsto.comp
      simpa only [coclosedCompact_eq_cocompact,← Metric.cobounded_eq_cocompact] using
        (tendsto_inv₀_cobounded : Tendsto Inv.inv (Bornology.cobounded ℂ) (𝓝 (0:ℂ)))
    apply ht.congr'
    have hn : ∀ᶠ z : ℂ in coclosedCompact ℂ, z ≠ 0 := by
      rw [coclosedCompact_eq_cocompact]
      exact isCompact_singleton.compl_mem_cocompact
    filter_upwards [hn] with z hz
    exact (q4 hz).symm
  · apply continuous_iff_continuousAt.mpr
    intro z
    by_cases hz : z=0
    · subst z
      have ht : Tendsto (fun z : ℂ => ((z⁻¹:ℂ):Sphere)) (𝓝[≠] (0:ℂ)) (𝓝 ∞) := by
        apply OnePoint.tendsto_coe_infty.comp
        simpa only [coclosedCompact_eq_cocompact,← Metric.cobounded_eq_cocompact] using
          (tendsto_inv₀_nhdsNE_zero : Tendsto Inv.inv (𝓝[≠] (0:ℂ)) (Bornology.cobounded ℂ))
      have hcon : Tendsto (fun z : ℂ => inv (z:Sphere)) (𝓝[≠] (0:ℂ)) (𝓝 ∞) := ht.congr'
        (Filter.Eventually.mono self_mem_nhdsWithin (fun z hz => (q4 hz).symm))
      have hw : ContinuousWithinAt (fun z : ℂ => inv (z:Sphere)) (univ \ {0}) 0 := by
        simpa only [ContinuousWithinAt,compl_eq_univ_sdiff,inv_zero] using hcon
      exact (continuousWithinAt_univ _ _).mp (continuousWithinAt_sdiff_self.mp hw)
    · apply (OnePoint.continuous_coe.continuousAt.comp (continuousAt_inv₀ hz)).congr_of_eventuallyEq
      filter_upwards [eventually_ne_nhds hz] with w hw
      exact q4 hw 

lemma inv_involutive : Function.Involutive inv := by
  intro p
  induction p using OnePoint.rec with
  | infty => simp
  | coe z =>
    by_cases hz : z=0
    · simp [hz]
    · rw [q4 hz,q4 (inv_ne_zero hz),inv_inv] 

def inversion : Sphere ≃ₜ Sphere where
  toFun := inv
  invFun := inv
  left_inv := inv_involutive
  right_inv := inv_involutive
  continuous_toFun := q5
  continuous_invFun := q5 

def coordinate (p : Sphere) : ℂ := p.elim 0 id 

@[simp] lemma q6 : coordinate ∞ = 0 := rfl
lemma coe_coordinate {p : Sphere} (hp : p ≠ ∞) : (coordinate p:Sphere)=p := by
  induction p using OnePoint.rec with
  | infty => exact (hp rfl).elim
  | coe z => rfl 

end CannonMobius
def chartTransform (p : Sphere) : Sphere ≃ₜ Sphere :=
  if p = ∞ then CannonMobius.inversion else Homeomorph.refl _ 

theorem q7 (p : Sphere) (z : ℂ) :
    chartSymm p z = chartTransform p (z : Sphere) := by
  unfold chartSymm chartTransform
  split_ifs <;> rfl 

theorem q8 (p : Sphere) : Function.Involutive (chartTransform p) := by
  by_cases hp : p = ∞
  · rw [chartTransform, if_pos hp]
    change Function.Involutive CannonMobius.inv
    exact CannonMobius.inv_involutive
  · simp only [chartTransform, if_neg hp, Homeomorph.refl_apply]
    exact fun _ => rfl 

theorem q9 (p q : Sphere) :
    chart p q = CannonMobius.coordinate (chartTransform p q) := by
  unfold chart chartTransform
  split_ifs <;> rfl 

theorem q10 (p q : Sphere) (hq : chartTransform p q ≠ ∞) :
    chartSymm p (chart p q) = q := by
  rw [q7, q9, CannonMobius.coe_coordinate hq]
  exact q8 p q 

theorem q11 (p : Sphere) : chartTransform p p ≠ ∞ := by
  by_cases hp : p = ∞
  · subst p
    rw [chartTransform, if_pos rfl]
    change CannonMobius.inv ∞ ≠ ∞
    exact OnePoint.coe_ne_infty 0
  · rw [chartTransform, if_neg hp]
    exact hp 

theorem q12 (p : Sphere) : chartSymm p (chart p p) = p :=
  q10 p p (q11 p) 

theorem q13 (p : Sphere) : Continuous (chartSymm p) := by
  have heq : chartSymm p = fun z : ℂ => chartTransform p (z : Sphere) :=
    funext (q7 p)
  rw [heq]
  exact (chartTransform p).continuous.comp OnePoint.continuous_coe 

theorem q14 (p : Sphere) :
    ∀ᶠ q in 𝓝 p, chartSymm p (chart p q) = q := by
  have hn : ∀ᶠ q in 𝓝 p, chartTransform p q ≠ ∞ :=
    ((chartTransform p).continuous.continuousAt).eventually
      (isOpen_compl_singleton.mem_nhds (q11 p))
  exact hn.mono (fun q hq => q10 p q hq) 

theorem IsConformalAt.comp {f g : Sphere → Sphere} {p : Sphere}
    (hg : IsConformalAt g (f p)) (hf : IsConformalAt f p) : IsConformalAt (g ∘ f) p := by
  obtain ⟨hfc, df, hdf, hfder⟩ := hf
  obtain ⟨hgc, dg, hdg, hgder⟩ := hg
  refine ⟨hgc.comp hfc, dg * df, mul_ne_zero hdg hdf, ?_⟩
  have hx : chart (f p) (f (chartSymm p (chart p p))) = chart (f p) (f p) := by
    rw [q12]
  have hgder' : HasDerivAt
      (fun z => chart (g (f p)) (g (chartSymm (f p) z))) dg
      (chart (f p) (f (chartSymm p (chart p p)))) := hx.symm ▸ hgder
  have hd := hgder'.comp (chart p p) hfder
  have hcont : Tendsto (fun z => f (chartSymm p z)) (𝓝 (chart p p)) (𝓝 (f p)) := by
    have hfc' : ContinuousAt f (chartSymm p (chart p p)) := by
      rw [q12]
      exact hfc
    have hc := hfc'.comp (q13 p).continuousAt
    simpa only [Function.comp_def, q12] using hc.tendsto
  have he := hcont.eventually (q14 (f p))
  apply hd.congr_of_eventuallyEq
  filter_upwards [he] with z hz
  change chart (g (f p)) (g (f (chartSymm p z))) =
    chart (g (f p)) (g (chartSymm (f p) (chart (f p) (f (chartSymm p z)))))
  rw [hz] 

def q15 (a b : ℂ) (ha : a ≠ 0) : ℂ ≃ₜ ℂ where
  toFun z := a * z + b
  invFun z := (z - b) / a
  left_inv z := by dsimp; field_simp; ring
  right_inv z := by dsimp; field_simp; ring
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop 

def q16 (a b : ℂ) (ha : a ≠ 0) : Sphere ≃ₜ Sphere :=
  (q15 a b ha).onePointCongr 

@[simp] theorem q17 (a b : ℂ) (ha : a ≠ 0) (z : ℂ) :
    q16 a b ha (z : Sphere) = ((a * z + b : ℂ) : Sphere) := rfl 

@[simp] theorem q18 (q : Sphere) :
    chart OnePoint.infty q = finiteCoord (sphereInv q) := by simp [chart] 

namespace CannonMobius
@[simp] lemma q19 (z : ℂ) : coordinate (z:Sphere)=z := rfl 

@[simp] lemma coordinate_inv_coe (z : ℂ) : coordinate (inv (z:Sphere))=z⁻¹ := by
  by_cases hz : z=0
  · simp [hz]
  · rw [q4 hz,q19] 

end CannonMobius
theorem q20 (z : ℂ) : finiteCoord (sphereInv (z : Sphere)) = z⁻¹ := by
  change CannonMobius.coordinate (CannonMobius.inv (z : Sphere)) = z⁻¹
  exact CannonMobius.coordinate_inv_coe z 

theorem q21 (a b : ℂ) (ha : a ≠ 0) (z : ℂ) :
    chart OnePoint.infty (q16 a b ha (chartSymm OnePoint.infty z)) = z / (a + b * z) := by
  by_cases hz : z = 0
  · simp [hz, chart, chartSymm, sphereInv, q16, finiteCoord]
  · have hden : a * z⁻¹ + b = (a + b * z) / z := by field_simp
    have hs : chartSymm OnePoint.infty z = ((z⁻¹ : ℂ) : Sphere) := by
      simp [chartSymm, sphereInv, hz]
    rw [hs, q17]
    rw [q18, q20, hden, inv_div] 

@[simp] theorem q22 (p z : ℂ) : chartSymm (p : Sphere) z = (z : Sphere) := by
  simp [chartSymm] 

@[simp] theorem q23 (p : ℂ) (q : Sphere) :
    chart (p : Sphere) q = finiteCoord q := by
  simp [chart] 

@[simp] theorem q24 : chart OnePoint.infty OnePoint.infty = 0 := by
  simp [finiteCoord] 

theorem q25 (a b : ℂ) (ha : a ≠ 0) (p : Sphere) :
    IsConformalAt (q16 a b ha) p := by
  refine ⟨(q16 a b ha).continuous.continuousAt, ?_⟩
  cases p using OnePoint.rec with
  | infty =>
    refine ⟨a⁻¹, inv_ne_zero ha, ?_⟩
    have hd := (hasDerivAt_id (0 : ℂ)).div
      ((hasDerivAt_const (0 : ℂ) a).add ((hasDerivAt_id (0 : ℂ)).const_mul b))
      (by simpa using ha)
    have heq : (fun z => chart (q16 a b ha OnePoint.infty)
        (q16 a b ha (chartSymm OnePoint.infty z))) = fun z => z / (a + b * z) := by
      funext z
      exact q21 a b ha z
    rw [heq, q24]
    have hscalar : (1 * (a + b * 0) - 0 * (0 + b * 1)) / (a + b * 0) ^ 2 = a⁻¹ := by
      simp only [mul_zero, add_zero, zero_mul, sub_zero, one_mul]
      field_simp
    rw [← hscalar]
    exact hd
  | coe z =>
    refine ⟨a, ha, ?_⟩
    simpa only [q17, q23, q22,
      finiteCoord, OnePoint.elim_some, id_eq, mul_one] using
        ((hasDerivAt_id z).const_mul a).add_const b 

/-- Sphere inversion exchanges zero and infinity and is its own inverse. -/
theorem q26 : Function.Involutive sphereInv := by
  intro p
  cases p using OnePoint.rec with
  | infty => simp [sphereInv]
  | coe z =>
    by_cases hz : z = 0
    · subst z
      simp [sphereInv]
    · simp [sphereInv, hz, inv_ne_zero hz] 

@[simp] theorem q27 (p : Sphere) : sphereInv (sphereInv p) = p :=
  q26 p 

/-- The concrete chart and inverse chart are inverse at all finite chart values. -/
theorem q28 (p : Sphere) (z : ℂ) :
    chart p (chartSymm p z) = z := by
  by_cases hp : p = ∞
  · simp [chart, chartSymm, hp, finiteCoord]
  · simp [chart, chartSymm, hp, finiteCoord] 

/-- The identity is conformal in both finite and infinite charts. -/
theorem q29 (p : Sphere) : IsConformalAt id p := by
  refine ⟨continuousAt_id, 1, one_ne_zero, ?_⟩
  have he : (fun z => chart (id p) (id (chartSymm p z))) = id := funext (q28 p)
  rw [he]
  exact hasDerivAt_id _ 

@[simp] theorem q30 (p : ℂ) : chart (p : Sphere) (p : Sphere) = p := by
  simp [finiteCoord] 

@[simp] theorem q31 : sphereInv ((0 : ℂ) : Sphere) = OnePoint.infty := by
  simp [sphereInv] 

theorem q32 (p : Sphere) : IsConformalAt CannonMobius.inversion p := by
  refine ⟨CannonMobius.inversion.continuous.continuousAt, ?_⟩
  cases p using OnePoint.rec with
  | infty =>
    refine ⟨1, one_ne_zero, ?_⟩
    have heq : (fun z => chart (sphereInv OnePoint.infty)
        (sphereInv (chartSymm OnePoint.infty z))) = id := by
      funext z
      simp only [q1, q23, chartSymm, ite_true,
        q27, finiteCoord, OnePoint.elim_some, id_eq]
    change HasDerivAt (fun z => chart (sphereInv OnePoint.infty)
      (sphereInv (chartSymm OnePoint.infty z))) 1 (chart OnePoint.infty OnePoint.infty)
    rw [heq, q24]
    exact hasDerivAt_id 0
  | coe z =>
    by_cases hz : z = 0
    · subst z
      refine ⟨1, one_ne_zero, ?_⟩
      have heq : (fun w => chart (sphereInv ((0 : ℂ) : Sphere))
          (sphereInv (chartSymm ((0 : ℂ) : Sphere) w))) = id := by
        funext w
        simp only [q31, q18, q22,
          q27, finiteCoord, OnePoint.elim_some, id_eq]
      change HasDerivAt (fun w => chart (sphereInv ((0 : ℂ) : Sphere))
        (sphereInv (chartSymm ((0 : ℂ) : Sphere) w))) 1 (chart ((0 : ℂ) : Sphere) ((0 : ℂ) : Sphere))
      rw [heq, q30]
      exact hasDerivAt_id 0
    · refine ⟨-(z ^ 2)⁻¹, neg_ne_zero.mpr (inv_ne_zero (pow_ne_zero _ hz)), ?_⟩
      have hfp : sphereInv (z : Sphere) = ((z⁻¹ : ℂ) : Sphere) := by simp [sphereInv, hz]
      change HasDerivAt (fun w => chart (sphereInv (z : Sphere))
        (sphereInv (chartSymm (z : Sphere) w))) _ (chart (z : Sphere) (z : Sphere))
      simpa only [hfp, q23, q22,
        q20, q2] using hasDerivAt_inv hz 

def q33 (p : Sphere) : Sphere ≃ₜ Sphere :=
  p.elim (Homeomorph.refl _) (fun z =>
    (q16 1 (-z) one_ne_zero).trans CannonMobius.inversion) 

theorem q34 (p q : Sphere) :
    IsConformalAt (q33 p) q := by
  cases p using OnePoint.rec with
  | infty => exact q29 q
  | coe z =>
    change IsConformalAt (CannonMobius.inversion ∘ q16 1 (-z) one_ne_zero) q
    exact (q32 _).comp (q25 _ _ _ q) 

theorem q35 (a b : ℂ) (ha : a ≠ 0) :
    (q16 a b ha).symm = q16 a⁻¹ (-b / a) (inv_ne_zero ha) := by
  apply Homeomorph.ext
  intro p
  cases p using OnePoint.rec with
  | infty => rfl
  | coe z =>
    change (((z - b) / a : ℂ) : Sphere) = ((a⁻¹ * z + -b / a : ℂ) : Sphere)
    congr 1
    ring 

theorem q36 (a b : ℂ) (ha : a ≠ 0) (p : Sphere) :
    IsConformalAt (q16 a b ha).symm p := by
  rw [q35]
  exact q25 _ _ _ p 

theorem q37 (p q : Sphere) :
    IsConformalAt (q33 p).symm q := by
  cases p using OnePoint.rec with
  | infty => exact q29 q
  | coe z =>
    change IsConformalAt ((q16 1 (-z) one_ne_zero).symm ∘ CannonMobius.inversion) q
    exact (q36 _ _ _ _).comp (q32 q) 

theorem q38 (e : Sphere ≃ₜ Sphere) (U : Set Sphere)
    (he : IsConformalOn e U) (hi : IsConformalOn e.symm (e '' U)) :
    IsConformalEquivalence e U (e '' U) := by
  refine ⟨he, mapsTo_image _ _, e.symm, hi, ?_, ?_, ?_⟩
  · rintro _ ⟨p, hp, rfl⟩
    simpa only [e.symm_apply_apply] using hp
  · intro p _
    exact e.symm_apply_apply p
  · intro p _
    exact e.apply_symm_apply p 

theorem q39 (p : Sphere) (U : Set Sphere) :
    IsConformalEquivalence (q33 p) U (q33 p '' U) :=
  q38 _ U (fun q _ => q34 p q)
    (fun q _ => q37 p q) 

theorem q40 (p : Sphere) : q33 p p = OnePoint.infty := by
  cases p using OnePoint.rec with
  | infty => rfl
  | coe z =>
    change CannonMobius.inv (q16 1 (-z) one_ne_zero (z : Sphere)) = OnePoint.infty
    have heq : q16 1 (-z) one_ne_zero (z : Sphere) = ((0 : ℂ) : Sphere) := by
      simp [q16, q15]
    rw [heq]
    exact CannonMobius.inv_zero 

theorem IsConformalOn.comp {f g : Sphere → Sphere} {U V : Set Sphere}
    (hg : IsConformalOn g V) (hf : IsConformalOn f U) (hUV : MapsTo f U V) :
    IsConformalOn (g ∘ f) U :=
  fun p hp => (hg (f p) (hUV hp)).comp (hf p hp)
theorem IsConformalEquivalence.trans
    {f g : Sphere → Sphere} {U V W : Set Sphere}
    (hf : IsConformalEquivalence f U V) (hg : IsConformalEquivalence g V W) :
    IsConformalEquivalence (g ∘ f) U W := by
  obtain ⟨hfc, hfUV, fi, hfic, hfiVU, hfleft, hfright⟩ := hf
  obtain ⟨hgc, hgVW, gi, hgic, hgiWV, hgleft, hgright⟩ := hg
  refine ⟨hgc.comp hfc hfUV, hgVW.comp hfUV, fi ∘ gi,
    hfic.comp hgic hgiWV, hfiVU.comp hgiWV, ?_, ?_⟩
  · intro z hz
    simp only [Function.comp_apply, hgleft (f z) (hfUV hz), hfleft z hz]
  · intro w hw
    simp only [Function.comp_apply, hfright (gi w) (hgiWV hw), hgright w hw]

end OMA.S_arxiv_2603_15098
open OMA.S_arxiv_2603_15098

theorem OMA.solution : OMA.R_arxiv_2603_15098_R1.H2 := by
  intro U ho hc
  obtain ⟨p, hp⟩ := hc.nonempty
  let g := q33 p
  refine ⟨g, g.isOpenMap U ho, hc.image g g.continuous.continuousOn,
    ⟨p, hp, q40 p⟩, ?_⟩
  intro V f hf
  exact (q39 p U).trans hf

end
