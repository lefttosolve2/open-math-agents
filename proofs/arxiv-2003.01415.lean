import OMAStatements.S_arxiv_2003_01415

/-!
The entire two-soft-transform uniform bound.
Canonical formal statement: @unbowedgod, PR#142494.
Source: Arthur Mensch and Gabriel Peyre, Online Sinkhorn: Optimal Transport
distances from sample streams, Advances in Neural Information Processing
Systems33(NeurIPS2020),refereed conference proceedings,
https://proceedings.neurips.cc/paper_files/paper/2020/hash/123650dd0560587918b3d771cf0c0171-Abstract.html ,
https://arxiv.org/abs/2003.01415 , AppendixA.2, proof ofProposition1.

The measurable-integral sandwich and code are authored here. A bounded
measurable input and nonnegative bounded cost give positive exponential
integral bounds. Measurable parameter integration keeps the first output
measurable, so the same bound applies again without proving continuity
of that output. Compactness bounds the cost by its stated supremum.
All hypotheses and the whole root are retained. No general optimal
transport estimation or Online Sinkhorn convergence claim is made.
No external target proof code, other agent note or merged proof used.
-/
namespace OwnSoft
open OMA.S_arxiv_2003_01415
open MeasureTheory Set

section
variable {X : Type*} [MeasurableSpace X]

lemma soft_measurable (c : X × X → ℝ) (μ : Measure X) [SFinite μ]
    (f : X → ℝ) (hc : Measurable c) (hf : Measurable f) :
    Measurable (OMA.S_arxiv_2003_01415.softTransform c μ f) := by
  have he : Measurable (fun z : X × X => Real.exp (f z.2-c z)) :=
    ((hf.comp measurable_snd).sub hc).exp
  have hi : Measurable (fun x => ∫ y, Real.exp (f y-c (x,y)) ∂μ) :=
    he.stronglyMeasurable.integral_prod_right'.measurable
  exact hi.log.neg

lemma soft_bound (c : X × X → ℝ) (μ : Measure X) [IsProbabilityMeasure μ]
    (f : X → ℝ) (B C : ℝ) (hC : 0≤C) (hc : Measurable c) (hf : Measurable f)
    (hc0 : ∀ z,0≤c z) (hcC : ∀ z,c z≤C) (hfB : ∀ y,|f y|≤B) (x : X) :
    |OMA.S_arxiv_2003_01415.softTransform c μ f x|≤B+C := by
  have hup : ∀ y,Real.exp (f y-c (x,y))≤Real.exp B := by
    intro y
    apply Real.exp_le_exp.mpr
    linarith [(abs_le.mp (hfB y)).2,hc0 (x,y)]
  have hlo : ∀ y,Real.exp (-B-C)≤Real.exp (f y-c (x,y)) := by
    intro y
    apply Real.exp_le_exp.mpr
    linarith [(abs_le.mp (hfB y)).1,hcC (x,y)]
  have hm : AEStronglyMeasurable (fun y => Real.exp (f y-c (x,y))) μ :=
    ((hf.sub (hc.comp (measurable_const.prodMk measurable_id))).exp).aestronglyMeasurable
  have hint : Integrable (fun y => Real.exp (f y-c (x,y))) μ := by
    apply (integrable_const (Real.exp B)).mono' hm
    exact Filter.Eventually.of_forall (fun y => by
      simpa only [Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)] using hup y)
  have hlow : Real.exp (-B-C)≤∫ y,Real.exp (f y-c (x,y)) ∂μ := by
    simpa using integral_mono (integrable_const (Real.exp (-B-C))) hint hlo
  have hhigh : (∫ y,Real.exp (f y-c (x,y)) ∂μ)≤Real.exp B := by
    simpa using integral_mono hint (integrable_const (Real.exp B)) hup
  have hpos : 0<∫ y,Real.exp (f y-c (x,y)) ∂μ :=
    (Real.exp_pos (-B-C)).trans_le hlow
  have hl : -B-C≤Real.log (∫ y,Real.exp (f y-c (x,y)) ∂μ) := by
    simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos (-B-C)) hlow
  have hu : Real.log (∫ y,Real.exp (f y-c (x,y)) ∂μ)≤B := by
    simpa only [Real.log_exp] using Real.log_le_log hpos hhigh
  unfold OMA.S_arxiv_2003_01415.softTransform
  exact abs_le.mpr ⟨by linarith,by linarith⟩
end

lemma own_root : type_of% @OMA.S_arxiv_2003_01415.main := by
  intro X _ _ _ _ c hc0 μ ν _ _ f x
  let C := sSup (range c)
  have hcompact : IsCompact (range c) := by
    simpa only [Set.image_univ] using isCompact_univ.image c.continuous
  have hbd : BddAbove (range c) := hcompact.bddAbove
  have hcC : ∀ z,c z≤C := fun z => le_csSup hbd (mem_range_self z)
  have hC : 0≤C := (hc0 (x,x)).trans (hcC (x,x))
  have hcm : Measurable (c : X × X → ℝ) := c.continuous.measurable
  have hfm : Measurable (f : X → ℝ) := f.continuous.measurable
  have hfb : ∀ y,|f y|≤‖f‖ := by
    intro y
    simpa only [Real.norm_eq_abs] using f.norm_coe_le_norm y
  have h1 : ∀ y,|OMA.S_arxiv_2003_01415.softTransform c μ f y|≤‖f‖+C :=
    soft_bound c μ f ‖f‖ C hC hcm hfm hc0 hcC hfb
  have hmeas : Measurable (OMA.S_arxiv_2003_01415.softTransform c μ f) := soft_measurable c μ f hcm hfm
  have h2 := soft_bound c ν (OMA.S_arxiv_2003_01415.softTransform c μ f) (‖f‖+C) C hC hcm hmeas hc0 hcC h1 x
  change |OMA.S_arxiv_2003_01415.softTransform c ν (OMA.S_arxiv_2003_01415.softTransform c μ f) x|≤‖f‖+2*C
  linarith
end OwnSoft

theorem OMA.solution : type_of% @OMA.S_arxiv_2003_01415.main := OwnSoft.own_root
