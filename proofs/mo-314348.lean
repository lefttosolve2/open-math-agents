import OMAStatements.S_mo_314348
import Mathlib

open MeasureTheory Set OMA.S_mo_314348

private abbrev E := ℝ × ℝ
private def box : Set E := Icc 0 1 ×ˢ Icc 0 1
private theorem box_convex : Convex ℝ box := (convex_Icc _ _).prod (convex_Icc _ _)
private theorem box_compact : IsCompact box := isCompact_Icc.prod isCompact_Icc

private noncomputable def pair (p q : E) : Measure E := Measure.dirac p + Measure.dirac q

private instance pair_finite (p q : E) : IsFiniteMeasure (pair p q) := by
  unfold pair
  infer_instance

private theorem pair_eval (p q : E) (f : E → ℝ) :
    (∫ x, f x ∂pair p q) = f p + f q := by
  rw [pair, integral_add_measure (integrable_dirac (by simp)) (integrable_dirac (by simp))]
  simp

private theorem maximal_pair {p q : E} (hp : p ∈ box) (hq : q ∈ box)
    (l : E → ℝ) (hc : Continuous l) (ha : AffineOn box l)
    (h01 : ∀ x ∈ box, l x ∈ Icc 0 1)
    (h0 : ∀ x ∈ box, l x = 0 ↔ x = p) (h1 : ∀ x ∈ box, l x = 1 ↔ x = q) :
    Maximal box (pair p q) := by
  have hp0 := (h0 p hp).mpr rfl
  have hq1 := (h1 q hq).mpr rfl
  refine ⟨?_, ?_⟩
  · rw [ae_iff]
    change pair p q boxᶜ = 0
    simp [pair, hp, hq]
  · intro μ _ hbox hdom
    have hl : ConvexOn ℝ box l := ⟨box_convex, fun x hx y hy a b ha' hb' hab =>
      le_of_eq (ha x hx y hy a b ha' hb' hab)⟩
    have hl' : ConvexOn ℝ box (fun x => 1 - l x) := by
      refine ⟨box_convex, ?_⟩
      intro x hx y hy a b ha' hb' hab
      change 1 - l (a • x + b • y) ≤ a * (1 - l x) + b * (1 - l y)
      rw [ha x hx y hy a b ha' hb' hab]
      nlinarith
    have hls : ConvexOn ℝ box (fun x => l x ^ 2) :=
      hl.pow (fun x hx => (h01 x hx).1) _
    have hls' : ConvexOn ℝ box (fun x => (1-l x) ^ 2) :=
      hl'.pow (fun x hx => sub_nonneg.mpr (h01 x hx).2) _
    let g (x : E) := l x ^ 2 + (1-l x) ^ 2
    have hg : Continuous g := by fun_prop
    have hgcv : ConvexOn ℝ box g := hls.add hls'
    have hgle (x : E) (hx : x ∈ box) : g x ≤ 1 := by
      have hh := mul_nonneg (h01 x hx).1 (sub_nonneg.mpr (h01 x hx).2)
      dsimp [g]
      nlinarith
    have hgi : Integrable g μ := by
      refine (integrable_const (1 : ℝ)).mono' hg.aestronglyMeasurable ?_
      filter_upwards [hbox] with x hx
      rw [Real.norm_eq_abs, abs_of_nonneg (by dsimp [g]; positivity)]
      exact hgle x hx
    have hli : Integrable l μ := by
      refine (integrable_const (1 : ℝ)).mono' hc.aestronglyMeasurable ?_
      filter_upwards [hbox] with x hx
      rw [Real.norm_eq_abs, abs_of_nonneg (h01 x hx).1]
      exact (h01 x hx).2
    have hm : (∫ x, (1 : ℝ) ∂μ) = 2 := by
      have hu := hdom (fun _ => (1 : ℝ)) continuousOn_const (convexOn_const _ box_convex)
      have hd := hdom (fun _ => (-1 : ℝ)) continuousOn_const (convexOn_const _ box_convex)
      rw [pair_eval] at hu hd
      rw [show (∫ x, (-1 : ℝ) ∂μ) = -(∫ x, (1 : ℝ) ∂μ) by rw [← integral_neg]] at hd
      norm_num at hu hd ⊢
      linarith
    have hle : g ≤ᵐ[μ] fun _ => (1 : ℝ) := by
      filter_upwards [hbox] with x hx using hgle x hx
    have he : (∫ x, g x ∂μ) = (∫ x, (1 : ℝ) ∂μ) := by
      apply le_antisymm (integral_mono_ae hgi (integrable_const _) hle)
      have hh := hdom g hg.continuousOn hgcv
      rw [pair_eval, hm] at *
      norm_num [g, hp0, hq1] at hh ⊢
      exact hh
    have hcon := (integral_eq_iff_of_ae_le hgi (integrable_const _) hle).mp he
    have hcorners : ∀ᵐ x ∂μ, x = p ∨ x = q := by
      filter_upwards [hbox,hcon] with x hx h
      change l x ^ 2 + (1-l x)^2 = 1 at h
      have hz : l x * (1-l x) = 0 := by nlinarith [h]
      rcases mul_eq_zero.mp hz with hz | hz
      · exact Or.inl ((h0 x hx).mp hz)
      · exact Or.inr ((h1 x hx).mp (by linarith))
    have hL : (∫ x, l x ∂μ) = 1 := by
      have hu := hdom l hc.continuousOn hl
      have hd := hdom (fun x => 1 - l x) (by fun_prop) hl'
      rw [pair_eval, hp0, hq1] at hu hd
      rw [integral_sub (integrable_const _) hli, hm] at hd
      linarith
    ext s hs
    have heq : (∫ x, s.indicator (fun _ => (1 : ℝ)) x ∂μ) =
        ∫ x, s.indicator (fun _ => (1 : ℝ)) x ∂pair p q := by
      let A := s.indicator (fun _ => (1 : ℝ)) p
      let B := s.indicator (fun _ => (1 : ℝ)) q
      rw [pair_eval]
      change _ = A + B
      have hF : (fun x => s.indicator (fun _ => (1 : ℝ)) x) =ᵐ[μ]
          fun x => A * (1-l x) + B * l x := by
        filter_upwards [hcorners] with x hx
        rcases hx with rfl | rfl <;> simp [A, B, hp0, hq1]
      have hIl : Integrable (fun x => 1 - l x) μ := (integrable_const (1 : ℝ)).sub hli
      rw [integral_congr_ae hF,
        integral_add (hIl.const_mul A) (hli.const_mul B),
        integral_const_mul, integral_const_mul, integral_sub (integrable_const _) hli, hm, hL]
      ring
    rw [integral_indicator hs, integral_indicator hs, integral_const, integral_const] at heq
    simp only [smul_eq_mul, mul_one] at heq
    apply_fun ENNReal.ofReal at heq
    simpa [Measure.real, ENNReal.ofReal_toReal (measure_ne_top _ _)] using heq

private noncomputable def rp : E → ℝ := fun x => (x.1+x.2)/2
private noncomputable def rq : E → ℝ := fun x => (x.1+1-x.2)/2

private theorem max_diag : Maximal box (pair (0,0) (1,1)) := by
  apply maximal_pair (by norm_num [box]) (by norm_num [box]) rp (by unfold rp; fun_prop)
  · intro x _ y _ a b _ _ _
    dsimp [rp]; ring
  · intro x hx
    rcases hx with ⟨⟨h1,h2⟩,h3,h4⟩
    exact ⟨by dsimp [rp]; linarith, by dsimp [rp]; linarith⟩
  · intro x hx
    rcases hx with ⟨⟨h1,h2⟩,h3,h4⟩
    constructor
    · intro h
      dsimp [rp] at h
      exact Prod.ext (by linarith) (by linarith)
    · rintro rfl; norm_num [rp]
  · intro x hx
    rcases hx with ⟨⟨h1,h2⟩,h3,h4⟩
    constructor
    · intro h
      dsimp [rp] at h
      exact Prod.ext (by linarith) (by linarith)
    · rintro rfl; norm_num [rp]

private theorem max_anti : Maximal box (pair (0,1) (1,0)) := by
  apply maximal_pair (by norm_num [box]) (by norm_num [box]) rq (by unfold rq; fun_prop)
  · intro x _ y _ a b _ _ hab
    dsimp [rq]; linear_combination -hab / 2
  · intro x hx
    rcases hx with ⟨⟨h1,h2⟩,h3,h4⟩
    exact ⟨by dsimp [rq]; linarith, by dsimp [rq]; linarith⟩
  · intro x hx
    rcases hx with ⟨⟨h1,h2⟩,h3,h4⟩
    constructor
    · intro h
      dsimp [rq] at h
      exact Prod.ext (by linarith) (by linarith)
    · rintro rfl; norm_num [rq]
  · intro x hx
    rcases hx with ⟨⟨h1,h2⟩,h3,h4⟩
    constructor
    · intro h
      dsimp [rq] at h
      exact Prod.ext (by linarith) (by linarith)
    · rintro rfl; norm_num [rq]

private noncomputable def posJ (ν : Measure E) [IsFiniteMeasure ν] : JordanDecomposition E :=
  ⟨ν, 0, Measure.MutuallySingular.zero_right⟩

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_314348.main) := by
  intro h
  let d := posJ (pair (0,0) (1,1))
  let e := posJ (pair (0,1) (1,0))
  have hd : Boundary box d.toSignedMeasure := by
    unfold Boundary
    rw [JordanDecomposition.toJordanDecomposition_toSignedMeasure]
    simpa [d, posJ] using max_diag
  have he : Boundary box e.toSignedMeasure := by
    unfold Boundary
    rw [JordanDecomposition.toJordanDecomposition_toSignedMeasure]
    simpa [e, posJ] using max_anti
  have hf := h E box box_compact box_convex d.toSignedMeasure e.toSignedMeasure hd he
  have H (f : E → ℝ) (_ : ContinuousOn f box) (hf' : AffineOn box f) :
      Evaluation d.toSignedMeasure f = Evaluation e.toSignedMeasure f := by
    unfold Evaluation
    simp only [JordanDecomposition.toJordanDecomposition_toSignedMeasure]
    simp only [d, e, posJ, integral_zero_measure, sub_zero, pair_eval]
    have h₁ := hf' (0,0) (by norm_num [box]) (1,1) (by norm_num [box])
      (1/2) (1/2) (by norm_num) (by norm_num) (by norm_num)
    have h₂ := hf' (0,1) (by norm_num [box]) (1,0) (by norm_num [box])
      (1/2) (1/2) (by norm_num) (by norm_num) (by norm_num)
    norm_num at h₁ h₂
    linarith
  have hd' := JordanDecomposition.toSignedMeasure_injective (hf H)
  have hh := congrArg (fun j : JordanDecomposition E => j.posPart ({(0,0)} : Set E)) hd'
  norm_num [d, e, posJ, pair, Measure.dirac_apply' _ (measurableSet_singleton _)] at hh
