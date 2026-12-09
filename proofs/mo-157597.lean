import OMAStatements.S_mo_157597

/-!
# Gaussian neighborhood mass in convex bodies

A long planar rhombus times a cube has a region near its right tip whose
relative volume is bounded below by a power of its transverse thickness.
Conditioning on the longitudinal Gaussian coordinate bounds the probability
of remaining inside by the width of the accessible transverse interval.

Shrinking a general body about an inball gives a uniform upper bound. The two
bounds characterize the admissible noise scales both at threshold one half
and for a dimension-dependent non-negligible threshold.

Source: https://mathoverflow.net/questions/157597
Credit: @Namedx2
-/

open Set Filter MeasureTheory ProbabilityTheory
open scoped ENNReal
open OMA.S_mo_157597

namespace OMA.GaussianCaps

private noncomputable abbrev G := gaussianReal 0 1

private lemma density_le_one (x : ℝ) : gaussianPDFReal 0 1 x ≤ 1 := by
  have hs : 1 ≤ Real.sqrt (2 * Real.pi) :=
    (Real.one_le_sqrt).2 (by linarith [Real.pi_gt_three])
  have he : Real.exp (-(x^2) / 2) ≤ 1 :=
    Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg x])
  simp only [gaussianPDFReal, NNReal.coe_one, mul_one, sub_zero]
  exact (mul_le_mul_of_nonneg_right (inv_le_one_of_one_le₀ hs) (Real.exp_pos _).le).trans
    (by simpa using he)

private lemma normal_interval (a b : ℝ) :
    G (Icc a b) ≤ ENNReal.ofReal (b - a) := by
  rw [gaussianReal_apply 0 (one_ne_zero : (1 : NNReal) ≠ 0)]
  calc
    _ ≤ ∫⁻ _ in Icc a b, (1 : ℝ≥0∞) := by
      apply lintegral_mono
      intro x
      simpa [gaussianPDF] using ENNReal.ofReal_le_ofReal (density_le_one x)
    _ = _ := by simp [Real.volume_Icc]

private lemma normal_second_moment : (∫ x : ℝ, x^2 ∂G) = 1 := by
  have hv := variance_fun_id_gaussianReal (μ := 0) (v := 1)
  rw [variance_eq_integral (X := fun x : ℝ => x) (by fun_prop)] at hv
  simpa using hv

private lemma normal_abs : (∫ x, |x| ∂G) ≤ 1 := by
  have h₁ : Integrable (fun x : ℝ => x) G :=
    (memLp_id_gaussianReal' 1 (by norm_num)).integrable (by norm_num)
  have h₂ : Integrable (fun x : ℝ => x^2) G :=
    (memLp_two_iff_integrable_sq (by fun_prop)).mp (memLp_id_gaussianReal' 2 (by norm_num))
  have hle : (∫ x, 2 * |x| ∂G) ≤ ∫ x, (1 + x^2) ∂G :=
    integral_mono (h₁.abs.const_mul 2) ((integrable_const (1 : ℝ)).add h₂)
      (fun x => show 2 * |x| ≤ 1 + x^2 by nlinarith [sq_abs x, sq_nonneg (|x| - 1)])
  rw [integral_const_mul, integral_add (integrable_const (1 : ℝ)) h₂, normal_second_moment] at hle
  simp [measureReal_def] at hle
  linarith

/-- The vertical slice at x has length 2 (a + b |x|). -/
private def tube (a b c : ℝ) : Set (ℝ × ℝ) :=
  {p | |p.2 - c| ≤ a + b * |p.1|}

private lemma tube_bound (a b c : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (G.prod G) (tube a b c) ≤ ENNReal.ofReal (2 * a + 2 * b) := by
  have ht : MeasurableSet (tube a b c) :=
    (isClosed_le (by fun_prop) (by fun_prop)).measurableSet
  have h₁ : Integrable (fun x : ℝ => x) G :=
    (memLp_id_gaussianReal' 1 (by norm_num)).integrable (by norm_num)
  have hi : Integrable (fun x : ℝ => 2 * a + (2 * b) * |x|) G :=
    (integrable_const _).add (h₁.abs.const_mul _)
  rw [Measure.prod_apply ht]
  calc
    _ ≤ ∫⁻ x, ENNReal.ofReal (2 * a + (2 * b) * |x|) ∂G := by
      apply lintegral_mono
      intro x
      let r := a + b * |x|
      have hr : 0 ≤ r := add_nonneg ha (mul_nonneg hb (abs_nonneg _))
      calc
        _ ≤ G (Icc (c - r) (c + r)) := by
          apply measure_mono
          intro v hv
          change |v - c| ≤ r at hv
          obtain ⟨hleft, hright⟩ := abs_le.mp hv
          exact ⟨by linarith, by linarith⟩
        _ ≤ _ := (normal_interval _ _).trans (by
          apply ENNReal.ofReal_le_ofReal
          dsimp [r]
          exact le_of_eq (by ring))
    _ = ENNReal.ofReal (∫ x, (2 * a + (2 * b) * |x|) ∂G) :=
      (ofReal_integral_eq_lintegral_ofReal hi
        (ae_of_all G (fun x => by positivity))).symm
    _ ≤ _ := by
      apply ENNReal.ofReal_le_ofReal
      rw [integral_add (integrable_const _) (h₁.abs.const_mul _)]
      simp only [integral_const, measureReal_def, measure_univ, ENNReal.toReal_one, one_smul]
      rw [integral_const_mul]
      linarith [mul_le_mul_of_nonneg_left normal_abs (show 0 ≤ 2*b by positivity)]


private def rhombus (L : ℝ) : Set (ℝ × ℝ) :=
  {p | |p.1| + L * |p.2| ≤ 2 * L}

private def cube (d : ℕ) : Set (Fin d → ℝ) :=
  Icc (fun _ => -1) (fun _ => 1)

def body (d : ℕ) (L : ℝ) : Set (Space d) := rhombus L ×ˢ cube d

private def outerBox (L : ℝ) : Set (ℝ × ℝ) :=
  Icc (-(2*L)) (2*L) ×ˢ Icc (-2) 2

private lemma rhombus_subset {L : ℝ} (hL : 0 < L) : rhombus L ⊆ outerBox L := by
  intro p hp
  change |p.1| + L * |p.2| ≤ 2 * L at hp
  have hx : |p.1| ≤ 2 * L := by linarith [mul_nonneg hL.le (abs_nonneg p.2)]
  have hv : |p.2| ≤ 2 := (mul_le_mul_iff_right₀ hL).mp
    (by linarith [abs_nonneg p.1] : L * |p.2| ≤ L * 2)
  exact ⟨abs_le.mp hx, abs_le.mp hv⟩

private lemma body_compact (d : ℕ) {L : ℝ} (hL : 0 < L) : IsCompact (body d L) := by
  have hBox : IsCompact (outerBox L) := isCompact_Icc.prod isCompact_Icc
  have hr : IsClosed (rhombus L) := isClosed_le (by fun_prop) continuous_const
  exact (hBox.of_isClosed_subset hr (rhombus_subset hL)).prod isCompact_Icc

private lemma body_convex (d : ℕ) {L : ℝ} (hL : 0 ≤ L) : Convex ℝ (body d L) := by
  have planar : Convex ℝ (rhombus L) := by
    intro x hx y hy a b ha hb hab
    change |x.1| + L * |x.2| ≤ 2 * L at hx
    change |y.1| + L * |y.2| ≤ 2 * L at hy
    change |a*x.1 + b*y.1| + L * |a*x.2 + b*y.2| ≤ 2*L
    have hcoord (u v : ℝ) : |a*u + b*v| ≤ a*|u| + b*|v| := by
      simpa [abs_mul, abs_of_nonneg ha, abs_of_nonneg hb] using abs_add_le (a*u) (b*v)
    calc
      _ ≤ a*|x.1| + b*|y.1| + L * (a*|x.2| + b*|y.2|) :=
        add_le_add (hcoord _ _) (mul_le_mul_of_nonneg_left (hcoord _ _) hL)
      _ = a*(|x.1|+L*|x.2|) + b*(|y.1|+L*|y.2|) := by ring
      _ ≤ a*(2*L) + b*(2*L) := add_le_add
        (mul_le_mul_of_nonneg_left hx ha) (mul_le_mul_of_nonneg_left hy hb)
      _ = _ := by rw [← add_mul, hab, one_mul]
  exact planar.prod (convex_Icc _ _)

private lemma body_fat (d : ℕ) {L : ℝ} (hL : 1 ≤ L) : FatBody (body d L) := by
  have hpos : 0 < L := by linarith
  refine ⟨body_compact d hpos, body_convex d hpos.le, 0, ?_⟩
  intro x hx
  change (x.1.1-0)^2 + (x.1.2-0)^2 + ∑ i, (x.2 i-0)^2 ≤ 1 at hx
  simp only [sub_zero] at hx
  have hs : 0 ≤ ∑ i, (x.2 i)^2 := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  have bound (z : ℝ) (hz : z^2 ≤ 1) : |z| ≤ 1 := by
    by_contra! hn
    nlinarith [sq_abs z, mul_self_lt_mul_self zero_le_one hn]
  have hx₁ := bound x.1.1 (by linarith [sq_nonneg x.1.2])
  have hx₂ := bound x.1.2 (by linarith [sq_nonneg x.1.1])
  have htail (i : Fin d) : |x.2 i| ≤ 1 := by
    apply bound
    have hi : (x.2 i)^2 ≤ ∑ j, (x.2 j)^2 :=
      Finset.single_le_sum (fun j _ => sq_nonneg (x.2 j)) (Finset.mem_univ i)
    linarith [sq_nonneg x.1.1, sq_nonneg x.1.2]
  exact ⟨by
    change |x.1.1| + L * |x.1.2| ≤ 2 * L
    linarith [mul_le_mul_of_nonneg_left hx₂ hpos.le],
    (fun i => (abs_le.mp (htail i)).1), (fun i => (abs_le.mp (htail i)).2)⟩

theorem body_symmetric (d : ℕ) (L : ℝ) (x : Space d) :
    -x ∈ body d L ↔ x ∈ body d L := by
  have hr : -x.1 ∈ rhombus L ↔ x.1 ∈ rhombus L := by simp [rhombus]
  have hc : -x.2 ∈ cube d ↔ x.2 ∈ cube d := by
    change ((∀ i, -1 ≤ -x.2 i) ∧ (∀ i, -x.2 i ≤ 1)) ↔
      ((∀ i, -1 ≤ x.2 i) ∧ (∀ i, x.2 i ≤ 1))
    constructor <;> rintro ⟨ha, hb⟩ <;> constructor <;> intro i <;>
      first | linarith [ha i] | linarith [hb i]
  exact and_congr hr hc


private lemma local_bound {d : ℕ} {L σ t : ℝ} (hL : 0 < L) (hσ : 0 < σ)
    (ht : 0 ≤ t) (y : Space d) (hy : L * (2 - t) ≤ y.1.1) :
    localMass (body d L) σ y ≤ 2 * (t / σ) + 2 * (1 / L) := by
  let T := tube (t / σ) (1 / L) (-y.1.2 / σ)
  have inc : {g : Space d | y + σ • g ∈ body d L} ⊆ T ×ˢ univ := by
    intro g hg
    refine ⟨?_, mem_univ _⟩
    have hr := hg.1
    change |y.1.1 + σ*g.1.1| + L * |y.1.2 + σ*g.1.2| ≤ 2*L at hr
    have hy' : L * |y.1.2 + σ*g.1.2| ≤ L*t + σ*|g.1.1| := by
      linarith [le_abs_self (y.1.1 + σ*g.1.1),
        mul_le_mul_of_nonneg_left (neg_abs_le g.1.1) hσ.le]
    have he : σ * |g.1.2 - (-y.1.2 / σ)| = |y.1.2 + σ*g.1.2| := by
      calc
        _ = |σ * (g.1.2 - (-y.1.2 / σ))| := by rw [abs_mul, abs_of_pos hσ]
        _ = _ := by
          congr 1
          field_simp
          ring
    change |g.1.2 - (-y.1.2 / σ)| ≤ t / σ + (1 / L) * |g.1.1|
    apply (mul_le_mul_iff_right₀ (mul_pos hL hσ)).mp
    calc
      _ = L * (σ * |g.1.2 - (-y.1.2 / σ)|) := by ring
      _ ≤ L*t + σ*|g.1.1| := by rw [he]; exact hy'
      _ = _ := by field_simp
  have hm :
      noise d {g : Space d | y + σ • g ∈ body d L} ≤
        ENNReal.ofReal (2 * (t / σ) + 2 * (1 / L)) := calc
    _ ≤ noise d (T ×ˢ univ) := measure_mono inc
    _ = (G.prod G) T := by simp [noise]
    _ ≤ _ := tube_bound _ _ _ (div_nonneg ht hσ.le) (by positivity)
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hm).trans_eq
    (ENNReal.toReal_ofReal (by positivity))

private def slab (L t : ℝ) : Set (ℝ × ℝ) :=
  Icc (L*(2-t)) (L*(2-t/2)) ×ˢ Icc (-(t/2)) (t/2)

private lemma slab_subset {L t : ℝ} (hL : 0 < L) (ht : t ≤ 1) :
    slab L t ⊆ rhombus L := by
  rintro ⟨x,v⟩ ⟨⟨hx₁,hx₂⟩,hv⟩
  have hx : 0 ≤ x := (mul_nonneg hL.le (by linarith : 0 ≤ 2-t)).trans hx₁
  have hv' : |v| ≤ t/2 := abs_le.mpr hv
  change |x| + L * |v| ≤ 2*L
  rw [abs_of_nonneg hx]
  change x ≤ L*(2-t/2) at hx₂
  linarith [mul_le_mul_of_nonneg_left hv' hL.le]

private lemma box_measure (d : ℕ) (a b c e : ℝ) (hab : a ≤ b) (hce : c ≤ e) :
    volume.real ((Icc a b ×ˢ Icc c e) ×ˢ cube d) = (b-a)*(e-c)*2^d := by
  change ((volume.prod volume).prod volume).real _ = _
  rw [measureReal_prod_prod, measureReal_prod_prod, Real.volume_real_Icc_of_le hab,
    Real.volume_real_Icc_of_le hce]
  have hc : volume.real (cube d) = (2:ℝ)^d := by
    norm_num [measureReal_def, cube, Real.volume_Icc_pi]
  rw [hc]

/-- A quantitative lower bound for the uniform mass of starting points with
local Gaussian acceptance probability below γ. -/
theorem cap_fraction (d : ℕ) {L σ γ : ℝ} (hL : 1 ≤ L) (hσ : 0 < σ)
    (hσ₁ : σ ≤ 1) (hγ : 0 < γ) (hγ₁ : γ ≤ 1) (hwide : 8 ≤ γ*L) :
    (σ * γ)^2 / 2048 ≤ badFraction (body d L) σ γ := by
  let t := σ * γ / 8
  have hl : 0 < L := by linarith
  have ht : 0 < t := by dsimp [t]; positivity
  have ht₁ : t ≤ 1 := by
    have hm := mul_le_mul hσ₁ hγ₁ hγ.le (by norm_num : (0 : ℝ) ≤ 1)
    dsimp [t]
    linarith
  let B := {y : Space d | y ∈ body d L ∧ localMass (body d L) σ y < γ}
  have inc : slab L t ×ˢ cube d ⊆ B := by
    intro y hy
    refine ⟨⟨slab_subset hl ht₁ hy.1, hy.2⟩, ?_⟩
    have hb := local_bound hl hσ ht.le y hy.1.1.1
    have h₁ : t / σ = γ / 8 := by dsimp [t]; field_simp
    have h₂ : 2 / L ≤ γ / 4 := (div_le_iff₀ hl).mpr (by linarith)
    rw [h₁, show 2 * (1/L) = 2/L by ring] at hb
    linarith
  have hupper : volume.real (body d L) ≤ 16 * L * 2^d := by
    have hcompact : IsCompact (outerBox L ×ˢ cube d) :=
      (isCompact_Icc.prod isCompact_Icc).prod isCompact_Icc
    have hu := measureReal_mono (μ := volume)
      (Set.prod_mono_left (t := cube d) (rhombus_subset hl))
      hcompact.measure_lt_top.ne
    have ho := box_measure d (-(2*L)) (2*L) (-2) 2 (by linarith) (by norm_num)
    change volume.real (body d L) ≤ volume.real (outerBox L ×ˢ cube d) at hu
    exact hu.trans (by unfold outerBox; rw [ho]; apply le_of_eq; ring)
  have hKfin := (body_compact d hl).measure_lt_top (μ := volume)
  have hBK : B ⊆ body d L := fun _ hy => hy.1
  have hmeas : volume.real (slab L t ×ˢ cube d) = L * t^2 / 2 * 2^d := by
    have hxx : L*(2-t) ≤ L*(2-t/2) := mul_le_mul_of_nonneg_left (by linarith) hl.le
    unfold slab
    rw [box_measure d _ _ _ _ hxx (by linarith)]
    ring
  have hlow := measureReal_mono (μ := volume) inc
    (lt_of_le_of_lt (measure_mono hBK) hKfin).ne
  rw [hmeas] at hlow
  have hKpos : 0 < volume.real (body d L) :=
    lt_of_lt_of_le (show 0 < L*t^2/2 * 2^d by positivity)
      (hlow.trans (measureReal_mono hBK hKfin.ne))
  change (σ*γ)^2/2048 ≤ volume.real B / volume.real (body d L)
  apply (le_div_iff₀ hKpos).mpr
  calc
    _ ≤ ((σ*γ)^2/2048) * (16*L*2^d) :=
      mul_le_mul_of_nonneg_left hupper (by positivity)
    _ = L * t^2 / 2 * 2^d := by dsimp [t]; ring
    _ ≤ _ := hlow


/-- The exceptional set in the uniform probability is Borel for a compact body. -/
theorem measurable_bad_set {d : ℕ} {K : Set (Space d)} (hK : IsCompact K) (σ γ : ℝ) :
    MeasurableSet {y | y ∈ K ∧ localMass K σ y < γ} := by
  let _ : IsProbabilityMeasure (noise d) := by unfold noise; infer_instance
  let E : Set (Space d × Space d) := (fun q => q.1 + σ • q.2) ⁻¹' K
  have hE : MeasurableSet E := hK.measurableSet.preimage (by fun_prop)
  have hm : Measurable (localMass K σ) :=
    (measurable_measure_prodMk_left (ν := noise d) hE).ennreal_toReal
  exact hK.measurableSet.inter (measurableSet_lt hm measurable_const)


open scoped Pointwise

/-- Squared Euclidean length in the coordinates of the original question. -/
private def lengthSq {d : ℕ} (x : Space d) : ℝ :=
  x.1.1 ^ 2 + x.1.2 ^ 2 + ∑ i, x.2 i ^ 2

private lemma lengthSq_nonneg {d : ℕ} (x : Space d) : 0 ≤ lengthSq x :=
  add_nonneg (add_nonneg (sq_nonneg _) (sq_nonneg _)) (Finset.sum_nonneg (fun _ _ => sq_nonneg _))

private lemma lengthSq_smul {d : ℕ} (a : ℝ) (x : Space d) :
    lengthSq (a • x) = a^2 * lengthSq x := by
  simp only [lengthSq, Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul,
    mul_pow, ← Finset.mul_sum]
  ring

/-- Gaussian mass of the open Euclidean ball of radius t. -/
private noncomputable def ballMass (d : ℕ) (t : ℝ) : ℝ :=
  (noise d).real {g | lengthSq g < t^2}

private instance noiseProbability (d : ℕ) : IsProbabilityMeasure (noise d) := by
  unfold noise
  infer_instance

private lemma ballMass_pos (d : ℕ) {t : ℝ} (ht : 0 < t) : 0 < ballMass d t := by
  let _ : Measure.IsOpenPosMeasure G := (gaussianReal_absolutelyContinuous' 0 one_ne_zero).isOpenPosMeasure
  let _ : Measure.IsOpenPosMeasure (noise d) := by unfold noise; infer_instance
  have ho : IsOpen {g : Space d | lengthSq g < t^2} :=
    isOpen_lt (by unfold lengthSq; fun_prop) continuous_const
  have hn : ({g : Space d | lengthSq g < t^2} : Set _).Nonempty := by
    refine ⟨0, ?_⟩
    simpa [lengthSq] using (sq_pos_of_pos ht)
  exact ENNReal.toReal_pos (ho.measure_ne_zero (noise d) hn) (measure_ne_top _ _)

private lemma sq_coordinate {d : ℕ} (q : Space d → ℝ)
    (hm : MeasurePreserving q (noise d) G) :
    Integrable (fun g => q g ^ 2) (noise d) ∧ (∫ g, q g ^ 2 ∂noise d) = 1 := by
  have hi : Integrable (fun x : ℝ => x^2) G :=
    (memLp_two_iff_integrable_sq (by fun_prop)).mp (memLp_id_gaussianReal' 2 (by norm_num))
  refine ⟨hm.integrable_comp_of_integrable hi, ?_⟩
  calc
    _ = ∫ x : ℝ, x^2 ∂((noise d).map q) :=
      (integral_map hm.measurable.aemeasurable (by fun_prop)).symm
    _ = 1 := by rw [hm.map_eq]; exact normal_second_moment

private lemma gaussian_length (d : ℕ) : Integrable (@lengthSq d) (noise d) ∧
    (∫ g, lengthSq g ∂noise d) = dimension d := by
  let tail := Measure.pi fun _ : Fin d => G
  have ha := sq_coordinate (d := d) (fun x => x.1.1)
    ((measurePreserving_fst (μ := G) (ν := G)).comp
      (measurePreserving_fst (μ := G.prod G) (ν := tail)))
  have hb := sq_coordinate (d := d) (fun x => x.1.2)
    ((measurePreserving_snd (μ := G) (ν := G)).comp
      (measurePreserving_fst (μ := G.prod G) (ν := tail)))
  have hc (i : Fin d) := sq_coordinate (d := d) (fun x => x.2 i)
    ((measurePreserving_eval (fun _ : Fin d => G) i).comp
      (measurePreserving_snd (μ := G.prod G) (ν := tail)))
  have hs : Integrable (fun x : Space d => ∑ i, x.2 i ^ 2) (noise d) :=
    integrable_finsetSum _ (fun i _ => (hc i).1)
  refine ⟨(ha.1.add hb.1).add hs, ?_⟩
  unfold lengthSq
  have hab : Integrable (fun g : Space d => g.1.1^2 + g.1.2^2) (noise d) := ha.1.add hb.1
  rw [integral_add hab hs, integral_add ha.1 hb.1, ha.2, hb.2,
    integral_finsetSum _ (fun i _ => (hc i).1)]
  simp [fun i => (hc i).2, dimension]
  ring

private lemma half_le_ballMass (d : ℕ) : (1/2 : ℝ) ≤ ballMass d (Real.sqrt (2 * dimension d)) := by
  have hN : 0 < dimension d := by unfold dimension; positivity
  have hi := gaussian_length d
  have h := mul_meas_ge_le_integral_of_nonneg
    (ae_of_all (noise d) (fun x => lengthSq_nonneg x)) hi.1 (2 * dimension d)
  rw [hi.2] at h
  let T := {x : Space d | 2 * dimension d ≤ lengthSq x}
  have hT : MeasurableSet T := measurableSet_le (by fun_prop) (by unfold lengthSq; fun_prop)
  have hprob : (noise d).real T ≤ 1 / 2 := by
    apply (mul_le_mul_iff_right₀ (show 0 < 2 * dimension d by positivity)).mp
    exact h.trans_eq (by ring)
  have he : {x : Space d | lengthSq x < (Real.sqrt (2 * dimension d))^2} = Tᶜ := by
    rw [Real.sq_sqrt (show 0 ≤ 2 * dimension d by positivity)]
    ext x
    change lengthSq x < 2 * dimension d ↔ ¬ 2 * dimension d ≤ lengthSq x
    exact lt_iff_not_ge
  unfold ballMass
  rw [he, measureReal_compl hT, probReal_univ]
  linarith

private lemma bad_le_one {d : ℕ} {K : Set (Space d)} (hK : IsCompact K) (σ γ : ℝ) :
    badFraction K σ γ ≤ 1 :=
  div_le_one_of_le₀ (measureReal_mono (fun _ hy => hy.1) hK.measure_lt_top.ne) measureReal_nonneg

/-- Removing a boundary layer of relative thickness σt leaves points with
Gaussian acceptance at least the standard normal mass of the radius-t ball. -/
private theorem boundary_layer {d : ℕ} {K : Set (Space d)} (hK : FatBody K)
    {σ t γ : ℝ} (hσ : 0 < σ) (ht : 0 < t) (hγ : γ ≤ ballMass d t) :
    badFraction K σ γ ≤ dimension d * (σ * t) := by
  obtain ⟨hcompact, hconv, c, hc⟩ := hK
  let r := σ*t
  have hr : 0 < r := mul_pos hσ ht
  have hN : 1 ≤ dimension d := by unfold dimension; linarith [Nat.cast_nonneg (α := ℝ) d]
  by_cases hsmall : r < 1
  · let C := (fun z : Space d => r • c + (1-r) • z) '' K
    have hcenter : c ∈ K := by
      apply hc
      simp [unitBall]
    have hCK : C ⊆ K := by
      rintro _ ⟨z, hz, rfl⟩
      exact hconv hcenter hz hr.le (by linarith) (by ring)
    let _ : (volume : Measure (Space d)).IsAddHaarMeasure :=
      Measure.prod.instIsAddHaarMeasure (volume : Measure (ℝ × ℝ)) (volume : Measure (Fin d → ℝ))
    have hvol : volume.real C = (1-r)^(d+2) * volume.real K := by
      have he : C = (fun v : Space d => r • c + v) '' ((1-r) • K) := by
        change (fun z : Space d => r • c + (1-r) • z) '' K =
          (fun v : Space d => r • c + v) '' ((fun z : Space d => (1-r) • z) '' K)
        rw [Set.image_image]
      have hdim : Module.finrank ℝ (Space d) = d+2 := by
        simp [Space, Module.finrank_prod, Nat.add_comm]
      rw [measureReal_def, he, Set.image_add_left, measure_preimage_add, Measure.addHaar_smul_of_nonneg volume (by linarith),
        hdim, ENNReal.toReal_mul, ENNReal.toReal_ofReal (pow_nonneg (by linarith) _)]
      rfl
    have hg : ∀ y ∈ C, γ ≤ localMass K σ y := by
      rintro _ ⟨z,hz,rfl⟩
      refine hγ.trans (measureReal_mono (μ := noise d) ?_)
      intro g hg
      change lengthSq g < t^2 at hg
      have hunit : c + t⁻¹ • g ∈ unitBall c := by
        change lengthSq ((c + t⁻¹ • g) - c) ≤ 1
        rw [add_sub_cancel_left, lengthSq_smul]
        calc
          _ ≤ (t⁻¹)^2 * t^2 := mul_le_mul_of_nonneg_left hg.le (sq_nonneg _)
          _ = 1 := by field_simp
      have hh := hconv (hc hunit) hz hr.le (show 0 ≤ 1-r by linarith) (show r+(1-r)=1 by ring)
      have he : r * t⁻¹ = σ := by dsimp [r]; field_simp
      rw [smul_add, smul_smul, he] at hh
      change (r • c + (1-r) • z) + σ • g ∈ K
      convert hh using 1
      abel
    let B := {y : Space d | y ∈ K ∧ localMass K σ y < γ}
    have hdiff : B ⊆ K \ C := fun y hy => ⟨hy.1, fun h => (not_lt_of_ge (hg y h)) hy.2⟩
    have hC : IsCompact C := hcompact.image (by fun_prop)
    have hKfin := hcompact.measure_lt_top (μ := volume)
    have hle := measureReal_mono (μ := volume) hdiff
      (lt_of_le_of_lt (measure_mono Set.sdiff_subset) hKfin).ne
    rw [measureReal_sdiff hCK hC.measurableSet hKfin.ne, hvol] at hle
    by_cases hp : volume.real K = 0
    · simp [badFraction, hp]
      positivity [hN,hr]
    · have hpos : 0 < volume.real K := lt_of_le_of_ne measureReal_nonneg (Ne.symm hp)
      apply (div_le_iff₀ hpos).mpr
      have hbern := one_add_mul_le_pow (a := -r) (by linarith) (d+2)
      have hh : 1 - (1-r)^(d+2) ≤ dimension d * r := by
        push_cast at hbern
        dsimp [dimension]
        linarith [show (1 + -r)^(d+2) = (1-r)^(d+2) by rfl]
      calc
        _ ≤ (1-(1-r)^(d+2)) * volume.real K := hle.trans_eq (by ring)
        _ ≤ _ := mul_le_mul_of_nonneg_right hh hpos.le
  · exact (bad_le_one hcompact σ γ).trans (one_le_mul_of_one_le_of_one_le hN (le_of_not_gt hsmall))

/-- For a Gaussian step of standard deviation σ, the bad fraction below
acceptance one half is at most n sqrt(2n) σ, uniformly in the convex body. -/
theorem half_bad_upper {d : ℕ} {K : Set (Space d)} (hK : FatBody K) {σ : ℝ} (hσ : 0 < σ) :
    badFraction K σ (1/2) ≤ dimension d * (σ * Real.sqrt (2 * dimension d)) :=
  boundary_layer hK hσ (Real.sqrt_pos.2 (by unfold dimension; positivity)) (half_le_ballMass d)

private lemma two_le_dimension (d : ℕ) : 2 ≤ dimension d := by
  unfold dimension
  linarith [Nat.cast_nonneg (α := ℝ) d]

private lemma half_bad_polynomial {d : ℕ} {K : Set (Space d)} (hK : FatBody K)
    {σ : ℝ} (hσ : 0 < σ) : badFraction K σ (1/2) ≤ σ * dimension d ^ 2 := by
  have hN := two_le_dimension d
  have hy : 0 ≤ dimension d * (dimension d - 2) := mul_nonneg (by linarith) (by linarith)
  have hs : Real.sqrt (2 * dimension d) ≤ dimension d :=
    Real.sqrt_le_iff.mpr ⟨by linarith, by nlinarith⟩
  calc
    _ ≤ _ := half_bad_upper hK hσ
    _ ≤ dimension d * (σ * dimension d) := by gcongr
    _ = _ := by ring

/-- For the fixed threshold one half, uniform negligibility over all body
families is equivalent to negligibility of the noise scale itself. -/
theorem fixed_half_iff {σ : ℕ → ℝ} (hσ : ∀ d, 0 < σ d)
    (hσ₁ : ∀ᶠ d in atTop, σ d ≤ 1) :
    (∀ K : (d : ℕ) → Set (Space d), (∀ d, FatBody (K d)) →
      Negligible (fun d => badFraction (K d) (σ d) (1/2))) ↔ Negligible σ := by
  constructor
  · intro allK k
    have hb := allK (fun d => body d 16) (fun d => body_fat d (by norm_num)) (k*2+1)
    filter_upwards [hb, hσ₁, eventually_ge_atTop 8192] with d hbad hs hd
    by_contra! hn
    let N := dimension d
    have hN : 0 < N := lt_of_lt_of_le (by norm_num) (two_le_dimension d)
    have hbig : (8192 : ℝ) ≤ N := by
      have e : (8192 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
      dsimp [N, dimension]
      linarith
    have lower := cap_fraction d (L := 16) (γ := 1/2) (by norm_num)
      (hσ d) hs (by norm_num) (by norm_num) (by norm_num)
    have hsquare : 1 ≤ (σ d * N^k)^2 := one_le_pow₀ hn
    have upper : 1 ≤ badFraction (body d 16) (σ d) (1/2) * N^(k*2+1) := calc
      1 ≤ (σ d * N^k)^2 * (N/8192) := one_le_mul_of_one_le_of_one_le hsquare (by linarith)
      _ = ((σ d * (1/2))^2 / 2048) * N^(k*2+1) := by rw [pow_add, pow_mul]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right lower (pow_nonneg hN.le _)
    exact (not_lt_of_ge upper) hbad
  · intro hn K hK k
    filter_upwards [hn (k+2)] with d hd
    calc
      _ ≤ (σ d * dimension d^2) * dimension d^k :=
        mul_le_mul_of_nonneg_right (half_bad_polynomial (hK d) (hσ d))
          (pow_nonneg (by linarith [two_le_dimension d]) _)
      _ = σ d * dimension d^(k+2) := by rw [pow_add]; ring
      _ < _ := hd

/-- A single non-negligible threshold, shared by all bodies, is available if
the noise is smaller than every inverse power along a suitable subsequence. -/
theorem uniform_threshold_of_subsequence {σ : ℕ → ℝ} (hσ : ∀ d, 0 < σ d)
    (hsub : ∀ k : ℕ, ∃ᶠ d in atTop, σ d * dimension d^k < 1) :
    ∃ γ : ℕ → ℝ, (∀ d, 0 < γ d ∧ γ d ≤ 1) ∧ ¬ Negligible γ ∧
      ∀ K : (d : ℕ) → Set (Space d), (∀ d, FatBody (K d)) →
        Negligible (fun d => badFraction (K d) (σ d) (γ d)) := by
  classical
  obtain ⟨φ, hφ, hrate⟩ := extraction_forall_of_frequently (fun j : ℕ => hsub (j+2))
  let tiny (d : ℕ) := 1 / (σ d * dimension d ^ (d+3))
  have ht (d : ℕ) : 0 < tiny d := by
    dsimp [tiny]
    exact div_pos zero_lt_one (mul_pos (hσ d) (pow_pos (by linarith [two_le_dimension d]) _))
  let γ (d : ℕ) : ℝ := if d ∈ range φ then 1/2 else ballMass d (tiny d)
  have hon (j : ℕ) : γ (φ j) = 1/2 := if_pos (mem_range_self j)
  refine ⟨γ, ?_, ?_, ?_⟩
  · intro d
    by_cases hm : d ∈ range φ
    · rw [show γ d = 1/2 from if_pos hm]
      norm_num
    · rw [show γ d = ballMass d (tiny d) from if_neg hm]
      exact ⟨ballMass_pos d (ht d), measureReal_le_one⟩
  · intro hn
    obtain ⟨D,hD⟩ := eventually_atTop.1 (hn 1)
    have h := hD (φ D) hφ.le_apply
    rw [hon, pow_one] at h
    linarith [two_le_dimension (φ D)]
  · intro K hK k
    filter_upwards [eventually_ge_atTop (φ k), eventually_ge_atTop k] with d hd hk
    have hN : 1 < dimension d := lt_of_lt_of_le (by norm_num) (two_le_dimension d)
    by_cases hm : d ∈ range φ
    · obtain ⟨j, rfl⟩ := hm
      have hj : k ≤ j := hφ.le_iff_le.mp hd
      rw [hon]
      calc
        _ ≤ (σ (φ j) * dimension (φ j)^2) * dimension (φ j)^k :=
          mul_le_mul_of_nonneg_right (half_bad_polynomial (hK _) (hσ _))
            (pow_nonneg (by linarith) _)
        _ = σ (φ j) * dimension (φ j)^(k+2) := by rw [pow_add]; ring
        _ ≤ σ (φ j) * dimension (φ j)^(j+2) := mul_le_mul_of_nonneg_left
          (pow_le_pow_right₀ hN.le (by omega)) (hσ _).le
        _ < _ := hrate j
    · have bound := boundary_layer (hK d) (hσ d) (ht d) (γ := ballMass d (tiny d)) le_rfl
      change badFraction (K d) (σ d) (γ d) * dimension d^k < 1
      rw [show γ d = ballMass d (tiny d) from if_neg hm]
      calc
        _ ≤ (dimension d * (σ d * tiny d)) * dimension d^k :=
          mul_le_mul_of_nonneg_right bound (pow_nonneg (by linarith) _)
        _ = dimension d^(k+1) / dimension d^(d+3) := by
          dsimp [tiny]
          rw [pow_succ]
          field_simp [(hσ d).ne', (show 0 < dimension d by linarith).ne']
          ring
        _ < 1 := (div_lt_one (pow_pos (by linarith) _)).mpr (pow_lt_pow_right₀ hN (by omega))

/-- The same subsequence condition is necessary even if the threshold is
allowed to depend on the entire convex body family. -/
theorem scale_characterization {σ : ℕ → ℝ} (hσ : ∀ d, 0 < σ d)
    (hσ₁ : ∀ᶠ d in atTop, σ d ≤ 1) :
    (∀ K : (d : ℕ) → Set (Space d), (∀ d, FatBody (K d)) →
      ∃ γ : ℕ → ℝ, (∀ d, 0 < γ d ∧ γ d ≤ 1) ∧ ¬ Negligible γ ∧
        Negligible (fun d => badFraction (K d) (σ d) (γ d))) ↔
      ∀ k : ℕ, ∃ᶠ d in atTop, σ d * dimension d^k < 1 := by
  constructor
  · intro allK l
    by_contra hn
    have hl : ∀ᶠ d in atTop, 1 ≤ σ d * dimension d^l := by
      change ¬¬ (∀ᶠ d in atTop, ¬ σ d * dimension d^l < 1) at hn
      simpa only [not_lt] using Classical.not_not.mp hn
    let L (d : ℕ) := dimension d^(d+2)
    have hd1 (d : ℕ) : 1 ≤ dimension d := (by linarith [two_le_dimension d])
    have hL (d : ℕ) : 1 ≤ L d := one_le_pow₀ (hd1 d)
    obtain ⟨γ, hγ, hnon, hbad⟩ := allK (fun d => body d (L d)) (fun d => body_fat d (hL d))
    apply hnon
    intro k
    filter_upwards [hbad ((l+k)*2+1), hσ₁, hl, eventually_ge_atTop (max 2048 k)] with d hb hs hσl hd
    by_contra! hg
    let N := dimension d
    have hN : 0 < N := lt_of_lt_of_le zero_lt_one (hd1 d)
    have hlarge : (2048 : ℝ) ≤ N := by
      have e : 2048 ≤ d := (le_max_left 2048 k).trans hd
      have e' : (2048 : ℝ) ≤ (d : ℝ) := by exact_mod_cast e
      dsimp [N, dimension]
      linarith
    have hp : N^(k+1) ≤ L d := pow_le_pow_right₀ (hd1 d)
      (by have := (le_max_right 2048 k).trans hd; omega)
    have hwide : 8 ≤ γ d * L d := calc
      8 ≤ N := by linarith
      _ = 1*N := (one_mul N).symm
      _ ≤ (γ d * N^k) * N := mul_le_mul_of_nonneg_right hg hN.le
      _ = γ d * N^(k+1) := by rw [pow_succ, mul_assoc]
      _ ≤ γ d * L d := mul_le_mul_of_nonneg_left hp (hγ d).1.le
    have lower := cap_fraction d (hL d) (hσ d) hs (hγ d).1 (hγ d).2 hwide
    have hprod : 1 ≤ σ d * γ d * N^(l+k) := calc
      1 ≤ (σ d * N^l) * (γ d * N^k) := one_le_mul_of_one_le_of_one_le hσl hg
      _ = _ := by rw [pow_add]; ring
    have hlast : 1 ≤ badFraction (body d (L d)) (σ d) (γ d) * N^((l+k)*2+1) := calc
      1 ≤ (σ d * γ d * N^(l+k))^2 * (N/2048) :=
        one_le_mul_of_one_le_of_one_le (one_le_pow₀ hprod) (by linarith)
      _ = ((σ d * γ d)^2 / 2048) * N^((l+k)*2+1) := by
        rw [pow_succ N ((l+k)*2), pow_mul]
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_right lower (pow_nonneg hN.le _)
    exact (not_lt_of_ge hlast) hb
  · intro hsub
    obtain ⟨γ, hγ, hnon, hK⟩ := uniform_threshold_of_subsequence hσ hsub
    exact fun K h => ⟨γ, hγ, hnon, hK K h⟩

end OMA.GaussianCaps

open OMA.GaussianCaps in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_157597.main) := by
  intro claim
  let σ (d : ℕ) := 1 / dimension d
  have hN (d : ℕ) : 1 ≤ dimension d := by linarith [two_le_dimension d]
  have hp (d : ℕ) : 0 < dimension d := lt_of_lt_of_le zero_lt_one (hN d)
  have hσ (d : ℕ) : 0 < σ d := div_pos zero_lt_one (hp d)
  have hσ₁ : ∀ᶠ d in atTop, σ d ≤ 1 :=
    Eventually.of_forall (fun d => (div_le_one (hp d)).mpr (hN d))
  have hsmall := (scale_characterization hσ hσ₁).mp
    (fun K hK => claim K hK σ hσ ⟨1, zero_lt_one, Eventually.of_forall (fun _ => le_rfl)⟩) 1
  exact hsmall (Eventually.of_forall (fun d => by simp [σ, (hp d).ne']))
